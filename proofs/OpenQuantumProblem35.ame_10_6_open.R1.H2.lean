import OMAReductions.R_OpenQuantumProblem35_ame_10_6_open_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators
open OpenQuantumProblem35 Finset Matrix Equiv

/-! Short proof of the even-party perfect-tensor cut-reduction and normalization theorem. -/

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_6_open_R1.H2 := by
  classical
  intro k d hk hd ψ h
  have hc (S : Finset (Fin (2 * k))) (s : S.card = k) : Sᶜ.card = k := by
    have := card_compl S; simp only [Fintype.card_fin] at this; omega
  let A (S : Finset (Fin (2 * k))) (s : S.card = k) : Matrix (Config k d) (Config k d) ℂ :=
    fun x z => ψ fun t => if p : t ∈ S then x ((S.orderIsoOfFin s).symm ⟨t, p⟩)
      else z ((Sᶜ.orderIsoOfFin (hc S s)).symm ⟨t, by simpa using p⟩)
  let N : ℂ := Fintype.card (Config k d)
  have hN : N ≠ 0 := by
    simp only [N, card_config, Nat.cast_pow]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have g (S : Finset (Fin (2 * k))) (s : S.card = k) : A S s * (A S s)ᴴ = maximallyMixed k d := by
    by_cases h0 : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S
    · exact h S s h0
    · have q := hc S s
      have hB' : (A Sᶜ q)ᴴ * A Sᶜ q = maximallyMixed k d := by
        have h1 : (N • A Sᶜ q) * (A Sᶜ q)ᴴ = 1 := by
          rw [smul_mul, h Sᶜ q (by simpa using h0), maximallyMixed, smul_smul, mul_inv_cancel₀ hN, one_smul]
        have := congrArg (N⁻¹ • ·) (mul_eq_one_comm.mp h1)
        rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hN, one_smul] at this; exact this
      have htr : A S s = (A Sᶜ q)ᵀ := by
        ext x z; apply congrArg (ψ ·); funext t
        by_cases p : t ∈ S
        · have np : t ∉ Sᶜ := by simpa using p
          rw [dif_pos p, dif_neg np]
          have ho {U V : Finset (Fin (2 * k))} (a : U.card = k) (b : V.card = k) (e : U = V)
              (u) (p : u ∈ U) (q : u ∈ V) :
              (U.orderIsoOfFin a).symm ⟨u, p⟩ = (V.orderIsoOfFin b).symm ⟨u, q⟩ := by subst e; rfl
          exact congrArg x (ho s (hc Sᶜ q) (compl_compl S).symm t p (by simpa using np))
        · rw [dif_neg p, dif_pos (by simpa using p)]
      rw [htr]; ext x y
      have w := congrFun (congrFun hB' y) x
      simp only [mul_apply, transpose_apply, conjTranspose_apply, maximallyMixed_apply] at w ⊢
      rw [sum_congr rfl fun _ _ => mul_comm _ _, w]
      by_cases e : x = y <;> simp [e, eq_comm]
  let m := (2 * k) / 2
  have hm : m = k := by omega
  let l := Nat.div_le_self (2 * k) 2
  have R (π : Perm (Fin (2 * k))) : HasMaximallyMixedFirstReduction m l (permuteState π ψ) := by
    let S := univ.filter fun t : Fin (2 * k) => (π t).1 < m
    have s : S.card = k := by
      have hb : S = univ.image fun i : Fin m => π.symm (leftIndex l i) := by
        ext t; simp only [S, mem_filter, mem_univ, true_and, mem_image, leftIndex]
        exact ⟨fun p => ⟨⟨(π t).1, p⟩, π.injective (by simp)⟩, fun ⟨i, e⟩ => e ▸ by simp [i.2]⟩
      rw [hb, card_image_of_injective _ fun (i j : Fin m) e => Fin.ext (congrArg (fun x : Fin (2 * k) => x.1)
        (show leftIndex l i = leftIndex l j by simpa using congrArg π e))]
      simp [hm]
    let o := S.orderIsoOfFin s
    let o' := Sᶜ.orderIsoOfFin (hc S s)
    let fL : Fin k → Fin m := fun i => ⟨(π (o i).1).1, (mem_filter.mp (o i).2).2⟩
    let eL := ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
      ⟨fun i j e => o.injective (Subtype.ext (π.injective (Fin.ext (congrArg (fun x : Fin m => x.1) e)))), by simp [hm]⟩)
    have q (j : Fin k) : ¬ (π (o' j).1).1 < m :=
      fun c => (mem_compl.mp (o' j).2) (mem_filter.mpr ⟨mem_univ _, c⟩)
    let fR : Fin k → Fin (2 * k - m) := fun j => ⟨(π (o' j).1).1 - m, by have := q j; omega⟩
    let eR := ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
      ⟨fun i j e => by
        apply o'.injective; apply Subtype.ext; apply π.injective
        have := q i; have := q j
        have : (π (o' i).1).1 - m = (π (o' j).1).1 - m := congrArg (fun x : Fin (2 * k - m) => x.1) e
        exact Fin.ext (by omega), by simp; omega⟩)
    let cR : Config (2 * k - m) d ≃ Config k d := arrowCongr eR.symm (.refl _)
    have hcp (x : Config m d) (z : Config (2 * k - m) d) :
        permuteState π ψ (combineFirst m l x z) = A S s (x ∘ eL) (cR z) := by
      apply congrArg (ψ ·); funext t
      by_cases p : t ∈ S
      · rw [dif_pos p]; simp only [permuteConfig, combineFirst, dif_pos (by simpa [S] using p), Function.comp_apply]
        exact congrArg x (Fin.ext (by change (π t).1 = (π (o (o.symm ⟨t, p⟩)).1).1; rw [o.apply_symm_apply]))
      · have ng : ¬ (π t).1 < m := fun c => p (mem_filter.mpr ⟨mem_univ _, c⟩)
        rw [dif_neg p]; simp only [permuteConfig, combineFirst, dif_neg ng,
          cR, arrowCongr_apply, symm_symm, refl_apply, Function.comp_apply]
        exact congrArg z (Fin.ext (by
          change (π t).1 - m = (π (o' (o'.symm ⟨t, by simpa using p⟩)).1).1 - m; rw [o'.apply_symm_apply]))
    ext x y
    simp only [reducedDensityFirst, hcp]
    rw [cR.sum_comp fun w => A S s (x ∘ eL) w * star (A S s (y ∘ eL) w)]
    have w := congrFun (congrFun (g S s) (x ∘ eL)) (y ∘ eL)
    simp only [mul_apply, conjTranspose_apply, maximallyMixed_apply] at w
    rw [w, maximallyMixed_apply]
    simp [show (x ∘ eL = y ∘ eL) ↔ x = y from
      ⟨fun e => funext fun i => by simpa using congrFun e (eL.symm i), congrArg (· ∘ eL)⟩, card_config, hm]
  refine ⟨?_, R⟩
  have htr := congrArg trace (show reducedDensityFirst m l ψ = maximallyMixed m d by
    simpa [HasMaximallyMixedFirstReduction, permuteState_refl] using R (.refl _))
  let eqv : Config m d × Config (2 * k - m) d ≃ Config (2 * k) d :=
    { toFun := fun p => combineFirst m l p.1 p.2
      invFun := fun c => (fun i => c (leftIndex l i), fun j => c (rightIndex l j))
      left_inv := fun p => by ext <;> simp
      right_inv := fun c => funext fun i => by
        by_cases p : i.1 < m
        · simp [combineFirst, p, leftIndex]
        · simp only [combineFirst, dif_neg p]; exact congrArg c (Fin.ext (by simp [rightIndex]; omega)) }
  have hl : (reducedDensityFirst m l ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]; push_cast; rw [← eqv.sum_comp, Fintype.sum_prod_type]
    simp [reducedDensityFirst, trace, Matrix.diag, eqv, Complex.mul_conj']
  have hN' : (Fintype.card (Config m d) : ℂ) ≠ 0 := by simpa [N, card_config, hm] using hN
  rw [hl, maximallyMixed, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hN'] at htr
  exact (isNormalized_iff_norm_sq_eq_one ψ).mpr (Complex.ofReal_injective (by simpa using htr))
