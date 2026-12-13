import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R1
import Mathlib.Analysis.Fourier.ZMod

/-! Short proof of the qudit Heisenberg–Weyl character criterion (`H2`). -/

open scoped BigOperators
open OpenQuantumProblem35

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R1.H2 := by
  classical
  intro n d m hd hm ψ hψ h
  cases d with
  | zero => omega
  | succ q =>
    let χ (b u : Fin m → ZMod (q + 1)) : ℂ := ∏ i, ZMod.stdAddChar (u i * b i)
    have hχadd (b u v : Fin m → ZMod (q + 1)) : χ b (u + v) = χ b u * χ b v := by
      simp [χ, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    have horth (u : Fin m → ZMod (q + 1)) :
        ∑ b : Fin m → ZMod (q + 1), χ b u = if u = 0 then ((q + 1 : ℕ) : ℂ) ^ m else 0 := by
      have h1 (t : ZMod (q + 1)) :
          ∑ j : ZMod (q + 1), ZMod.stdAddChar (t * j) = if t = 0 then ((q + 1 : ℕ) : ℂ) else 0 := by
        by_cases ht : t = 0
        · simp [ht, ZMod.card]
        · simpa [ht] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (q + 1) ht)
      dsimp only [χ]
      rw [← Fintype.prod_sum (fun (i : Fin m) (j : ZMod (q + 1)) => ZMod.stdAddChar (u i * j))]
      simp_rw [h1]
      by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by simpa [funext_iff] using hu
        simp only [if_neg hu]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    have hcp (b x : Fin (q + 1)) :
        Complex.exp (2 * Real.pi * Complex.I * (((b.1 * x.1 : ℕ) : ℂ)) / ((q + 1 : ℕ) : ℂ)) =
          ZMod.stdAddChar (N := q + 1) (x * b) := by
      have e := ZMod.stdAddChar_coe (N := q + 1) (b.1 * x.1 : ℕ)
      push_cast at e ⊢
      have hb : (b.1 : ZMod (q + 1)) = b := ZMod.natCast_zmod_val (n := q + 1) b
      have hx : (x.1 : ZMod (q + 1)) = x := ZMod.natCast_zmod_val (n := q + 1) x
      rw [hb, hx] at e
      exact e.symm.trans (congrArg _ (mul_comm (b : ZMod (q + 1)) x))
    let eqv : Config m (q + 1) × Config (n - m) (q + 1) ≃ Config n (q + 1) :=
      { toFun := fun p => combineFirst m hm p.1 p.2
        invFun := fun x => (fun i => x (leftIndex hm i), fun j => x (rightIndex hm j))
        left_inv := fun p => by ext <;> simp
        right_inv := fun x => by
          funext j
          by_cases hj : j.1 < m
          · simp [combineFirst, hj, leftIndex]
          · simp only [combineFirst, dif_neg hj]
            exact congrArg x (Fin.ext (by simp [rightIndex]; omega)) }
    have hmom_cfg (a b : Config m (q + 1)) :
        ∑ k : Config m (q + 1), χ b k * reducedDensityFirst m hm ψ (k + a) k =
          if a = 0 ∧ b = 0 then 1 else 0 := by
      have hrf : ∑ k : Config m (q + 1), χ b k * reducedDensityFirst m hm ψ (k + a) k =
          ∑ x : Config n (q + 1), star (ψ x) * χ b (fun i => x (leftIndex hm i)) *
            ψ (fun j => if hj : j.1 < m then x j + a ⟨j.1, hj⟩ else x j) := by
        rw [← eqv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [eqv, Equiv.coe_fn_mk, combineFirst_leftIndex, reducedDensityFirst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hs : (fun j : Fin n => if hj : j.1 < m then
            combineFirst m hm k z j + a ⟨j.1, hj⟩ else combineFirst m hm k z j) =
            combineFirst m hm (k + a) z := by
          funext j; by_cases hj : j.1 < m <;> simp [combineFirst, hj]
        rw [hs]; ring
      rw [hrf]
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩
        have hn := congrArg Complex.ofReal ((isNormalized_iff_norm_sq_eq_one ψ).mp hψ)
        rw [EuclideanSpace.norm_sq_eq] at hn
        push_cast at hn
        rw [if_pos ⟨rfl, rfl⟩, ← hn]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h0 : (fun j : Fin n => if hj : j.1 < m then x j + (0 : Config m (q + 1)) ⟨j.1, hj⟩ else x j) = x := by
          funext j; by_cases hj : j.1 < m <;> simp [hj]
        have hc0 : χ (0 : Config m (q + 1)) (fun i => x (leftIndex hm i)) = 1 := by
          have h1 (f : Fin m → ZMod (q + 1)) : χ 0 f = 1 := by simp [χ]
          exact h1 (fun i => x (leftIndex hm i))
        rw [h0, hc0, mul_one, Complex.star_def, Complex.conj_mul']
      · rw [if_neg hab]
        have hne : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
          by_contra! he
          exact hab ⟨funext fun i => Fin.ext (he i).1, funext fun i => Fin.ext (he i).2⟩
        have hz := h a b hne
        simp only [hcp] at hz
        exact hz
    have hmom (a b : Fin m → ZMod (q + 1)) :
        ∑ k : Fin m → ZMod (q + 1), χ b k * reducedDensityFirst m hm ψ (k + a) k =
          if a = 0 ∧ b = 0 then 1 else 0 := hmom_cfg a b
    ext v u
    rw [maximallyMixed_apply, card_config]
    let u' : Fin m → ZMod (q + 1) := u
    let v' : Fin m → ZMod (q + 1) := v
    have hinv : (if v' - u' = 0 then (1 : ℂ) else 0) =
        ((q + 1 : ℕ) : ℂ) ^ m * reducedDensityFirst m hm ψ v u := by
      have h1 : (if v' - u' = 0 then (1 : ℂ) else 0) =
          ∑ b : Fin m → ZMod (q + 1), χ b (-u') * (if v' - u' = 0 ∧ b = 0 then 1 else 0) := by
        by_cases hv : v' - u' = 0 <;> simp [hv, χ]
      rw [h1]
      have h2 : (∑ b : Fin m → ZMod (q + 1), χ b (-u') * (if v' - u' = 0 ∧ b = 0 then 1 else 0)) =
          ∑ b : Fin m → ZMod (q + 1), ∑ k : Fin m → ZMod (q + 1),
            χ b (-u' + k) * reducedDensityFirst m hm ψ (k + (v' - u')) k := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hmom (v' - u') b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← hχadd]
      rw [h2, Finset.sum_comm]
      have h3 : (∑ k : Fin m → ZMod (q + 1), ∑ b : Fin m → ZMod (q + 1),
            χ b (-u' + k) * reducedDensityFirst m hm ψ (k + (v' - u')) k) =
          ∑ k : Fin m → ZMod (q + 1),
            (if -u' + k = 0 then ((q + 1 : ℕ) : ℂ) ^ m else 0) *
              reducedDensityFirst m hm ψ (k + (v' - u')) k :=
        Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, horth (-u' + k)]
      rw [h3, Finset.sum_eq_single u']
      · rw [neg_add_cancel, if_pos rfl]
        exact congrArg (fun w => ((q + 1 : ℕ) : ℂ) ^ m * reducedDensityFirst m hm ψ w u) (add_sub_cancel u' v')
      · intro k _ hne
        have hnk : -u' + k ≠ 0 := fun h0 => hne (by
          rw [← zero_add k, ← add_neg_cancel u', add_assoc, h0, add_zero])
        rw [if_neg hnk, zero_mul]
      · simp
    have hnz : ((q + 1 : ℕ) : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
    by_cases hv : v = u
    · rw [if_pos hv, Nat.cast_pow]
      rw [sub_eq_zero.mpr (show v' = u' from hv), if_pos rfl] at hinv
      exact eq_inv_of_mul_eq_one_right hinv.symm
    · rw [if_neg hv]
      rw [if_neg (sub_ne_zero.mpr (show v' ≠ u' from hv))] at hinv
      exact (mul_eq_zero.mp hinv.symm).resolve_left hnz
