import OMAReductions.R_OpenQuantumProblem35_ame_10_6_open_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Proof of the general even-party perfect-tensor cut-reduction and normalization theorem
(`OpenQuantumProblem35.ame_10_6_open.R1.H2`, Goyeneche et al. 2015 Prop. 1; Helwig et al. 2012). -/

open scoped BigOperators
open OpenQuantumProblem35

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_6_open_R1.H2 := by
  classical
  intro k d hk hd ψ h
  have hcard_compl (S : Finset (Fin (2 * k))) (hS : S.card = k) : Sᶜ.card = k := by
    have hc := Finset.card_compl S
    simp only [Fintype.card_fin] at hc
    omega
  let cutMat (S : Finset (Fin (2 * k))) (hS : S.card = k) :
      Matrix (Config k d) (Config k d) ℂ := fun x z =>
    ψ (fun t =>
      if ht : t ∈ S then
        x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
      else
        z ((Sᶜ.orderIsoOfFin (hcard_compl S hS)).symm ⟨t, by simpa using ht⟩))
  have hdk_ne : ((Fintype.card (Config k d) : ℂ)) ≠ 0 := by
    rw [card_config, Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  -- Step 1: Extend from cuts containing 0 to all k-subsets via left/right unitarity equivalence
  have hAll (S : Finset (Fin (2 * k))) (hS : S.card = k) :
      cutMat S hS * (cutMat S hS).conjTranspose = maximallyMixed k d := by
    let zero : Fin (2 * k) := ⟨0, by omega⟩
    by_cases h0 : zero ∈ S
    · exact h S hS h0
    · have h0c : zero ∈ Sᶜ := by simpa using h0
      have hSc : Sᶜ.card = k := hcard_compl S hS
      have hB : cutMat Sᶜ hSc * (cutMat Sᶜ hSc).conjTranspose = maximallyMixed k d :=
        h Sᶜ hSc h0c
      have hmul1 : (((Fintype.card (Config k d) : ℂ)) • cutMat Sᶜ hSc) *
          (cutMat Sᶜ hSc).conjTranspose = 1 := by
        rw [Matrix.smul_mul, hB, maximallyMixed, smul_smul, mul_inv_cancel₀ hdk_ne, one_smul]
      have hmul2 : (cutMat Sᶜ hSc).conjTranspose *
          (((Fintype.card (Config k d) : ℂ)) • cutMat Sᶜ hSc) = 1 :=
        mul_eq_one_comm.mp hmul1
      have hB' : (cutMat Sᶜ hSc).conjTranspose * cutMat Sᶜ hSc = maximallyMixed k d := by
        have h1 := congrArg (fun M => ((Fintype.card (Config k d) : ℂ)⁻¹) • M) hmul2
        rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hdk_ne, one_smul] at h1
        exact h1
      -- Show cutMat S hS = (cutMat Sᶜ hSc)ᵀ
      have htr : cutMat S hS = (cutMat Sᶜ hSc).transpose := by
        ext x z
        simp only [cutMat]
        apply congrArg (fun c : Config (2 * k) d => ψ c)
        funext t
        by_cases ht : t ∈ S
        · have hnt : t ∉ Sᶜ := by simpa using ht
          rw [dif_pos ht, dif_neg hnt]
          congr 1
          have horder_eq : ∀ {A B : Finset (Fin (2 * k))} (hA : A.card = k) (hB : B.card = k)
              (hAB : A = B) (u : Fin (2 * k)) (huA : u ∈ A) (huB : u ∈ B),
              (A.orderIsoOfFin hA).symm ⟨u, huA⟩ = (B.orderIsoOfFin hB).symm ⟨u, huB⟩ := by
            rintro A _ hA hB rfl u huA huB; rfl
          exact (horder_eq (hcard_compl Sᶜ hSc) hS (compl_compl S) t (by simpa using hnt) ht).symm
        · have htc : t ∈ Sᶜ := by simpa using ht
          rw [dif_neg ht, dif_pos htc]
      rw [htr]
      ext x y
      have hBxy := congrFun (congrFun hB' y) x
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        maximallyMixed_apply] at hBxy ⊢
      have hsum : ∑ z : Config k d, cutMat Sᶜ hSc z x * star (cutMat Sᶜ hSc z y) =
          ∑ z : Config k d, star (cutMat Sᶜ hSc z y) * cutMat Sᶜ hSc z x :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hsum, hBxy]
      by_cases hxy : x = y <;> simp [hxy, eq_comm]
  -- Step 2: Normalization from the trace of A_{S0} * A_{S0}ᴴ = maximallyMixed k d
  have hNorm : IsNormalized ψ := by
    let S0 : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => t.1 < k)
    have hS0 : S0.card = k := by
      have hbij : S0 = Finset.univ.image (leftIndex (m := k) (n := 2 * k) (by omega)) := by
        ext t
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, leftIndex]
        constructor
        · intro ht; exact ⟨⟨t.1, ht⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro i j hij; exact Fin.ext (congrArg (fun x : Fin (2 * k) => x.1) hij)
    have hA0 := hAll S0 hS0
    have htr := congrArg Matrix.trace hA0
    have hrhs : (maximallyMixed k d).trace = 1 := by
      rw [maximallyMixed, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hdk_ne]
    let eqv : Config k d × Config k d ≃ Config (2 * k) d :=
      { toFun := fun p t =>
          if ht : t ∈ S0 then
            p.1 ((S0.orderIsoOfFin hS0).symm ⟨t, ht⟩)
          else
            p.2 ((S0ᶜ.orderIsoOfFin (hcard_compl S0 hS0)).symm ⟨t, by simpa using ht⟩)
        invFun := fun c =>
          (fun i => c (S0.orderIsoOfFin hS0 i).1,
           fun j => c (S0ᶜ.orderIsoOfFin (hcard_compl S0 hS0) j).1)
        left_inv := fun p => by
          apply Prod.ext <;> funext i <;> dsimp only
          · rw [dif_pos (S0.orderIsoOfFin hS0 i).2]
            exact congrArg p.1 ((S0.orderIsoOfFin hS0).symm_apply_apply i)
          · have hj : (S0ᶜ.orderIsoOfFin (hcard_compl S0 hS0) i).1 ∉ S0 :=
              Finset.mem_compl.mp (S0ᶜ.orderIsoOfFin (hcard_compl S0 hS0) i).2
            rw [dif_neg hj]
            exact congrArg p.2 ((S0ᶜ.orderIsoOfFin (hcard_compl S0 hS0)).symm_apply_apply i)
        right_inv := fun c => by
          funext t
          by_cases ht : t ∈ S0
          · simp [ht]
          · simp [ht] }
    have hlhs : (cutMat S0 hS0 * (cutMat S0 hS0).conjTranspose).trace =
        ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      rw [← eqv.sum_comp, Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.conjTranspose_apply]
      simp only [cutMat, eqv, Equiv.coe_fn_mk]
      rw [Complex.star_def, Complex.mul_conj']
    rw [hlhs, hrhs] at htr
    exact (isNormalized_iff_norm_sq_eq_one ψ).mpr (Complex.ofReal_injective (by simpa using htr))
  -- Step 3: Arbitrary permutation π ∈ Equiv.Perm (Fin (2 * k))
  refine ⟨hNorm, fun π => ?_⟩
  have hm_eq : (2 * k) / 2 = k := by omega
  let hm : (2 * k) / 2 ≤ 2 * k := Nat.div_le_self (2 * k) 2
  let eIdx : Fin ((2 * k) / 2) ≃ Fin k := finCongr hm_eq
  let eIdxR : Fin (2 * k - (2 * k) / 2) ≃ Fin k := finCongr (by omega)
  let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => (π t).1 < (2 * k) / 2)
  have hS : S.card = k := by
    have hbij : S = Finset.univ.image (fun i : Fin ((2 * k) / 2) => π.symm (leftIndex hm i)) := by
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, leftIndex]
      constructor
      · intro ht
        refine ⟨⟨(π t).1, ht⟩, ?_⟩
        apply π.injective
        simp
      · rintro ⟨i, rfl⟩
        simpa using i.2
    rw [hbij, Finset.card_image_of_injective]
    · simp [hm_eq]
    · intro i j hij
      have h1 : leftIndex hm i = leftIndex hm j := by
        have := congrArg π hij
        simpa using this
      exact Fin.ext (congrArg (fun x : Fin (2 * k) => x.1) h1)
  -- Left and right index bijections induced by π between canonical orderIsoOfFin and Fin ((2*k)/2)
  let fL : Fin k → Fin ((2 * k) / 2) := fun i =>
    ⟨(π (S.orderIsoOfFin hS i).1).1, (Finset.mem_filter.mp (S.orderIsoOfFin hS i).2).2⟩
  have hfL_inj : Function.Injective fL := by
    intro i j hij
    apply (S.orderIsoOfFin hS).injective
    apply Subtype.ext
    apply π.injective
    exact Fin.ext (congrArg (fun x : Fin ((2 * k) / 2) => x.1) hij)
  let eL : Fin k ≃ Fin ((2 * k) / 2) :=
    Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr ⟨hfL_inj, by simp [hm_eq]⟩)
  have hmemSc (j : Fin k) : ¬ (π (Sᶜ.orderIsoOfFin (hcard_compl S hS) j).1).1 < (2 * k) / 2 :=
    fun hc => (Finset.mem_compl.mp (Sᶜ.orderIsoOfFin (hcard_compl S hS) j).2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  let fR : Fin k → Fin (2 * k - (2 * k) / 2) := fun j =>
    ⟨(π (Sᶜ.orderIsoOfFin (hcard_compl S hS) j).1).1 - (2 * k) / 2, by
      have hlt := hmemSc j; omega⟩
  have hfR_inj : Function.Injective fR := by
    intro i j hij
    apply (Sᶜ.orderIsoOfFin (hcard_compl S hS)).injective
    apply Subtype.ext
    apply π.injective
    have hi := hmemSc i
    have hj := hmemSc j
    have hv : (π (Sᶜ.orderIsoOfFin (hcard_compl S hS) i).1).1 - (2 * k) / 2 =
        (π (Sᶜ.orderIsoOfFin (hcard_compl S hS) j).1).1 - (2 * k) / 2 :=
      congrArg (fun x : Fin (2 * k - (2 * k) / 2) => x.1) hij
    exact Fin.ext (by omega)
  let eR : Fin k ≃ Fin (2 * k - (2 * k) / 2) :=
    Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr ⟨hfR_inj, by simp; omega⟩)
  let cfgR : Config (2 * k - (2 * k) / 2) d ≃ Config k d := Equiv.arrowCongr eR.symm (Equiv.refl _)
  have hcomp (x : Config ((2 * k) / 2) d) (z : Config (2 * k - (2 * k) / 2) d) :
      permuteState π ψ (combineFirst ((2 * k) / 2) hm x z) =
        cutMat S hS (x ∘ eL) (cfgR z) := by
    simp only [permuteState_apply, cutMat]
    apply congrArg (fun c : Config (2 * k) d => ψ c)
    funext t
    by_cases ht : t ∈ S
    · have hlt : (π t).1 < (2 * k) / 2 := by simpa [S] using ht
      rw [dif_pos ht]
      simp only [permuteConfig, combineFirst, dif_pos hlt, Function.comp_apply]
      congr 1
      apply Fin.ext
      change (π t).1 = (π (S.orderIsoOfFin hS ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)).1).1
      rw [(S.orderIsoOfFin hS).apply_symm_apply]
    · have hge : ¬ (π t).1 < (2 * k) / 2 := by simpa [S] using ht
      rw [dif_neg ht]
      simp only [permuteConfig, combineFirst, dif_neg hge, cfgR, Equiv.arrowCongr_apply, Equiv.symm_symm,
        Equiv.refl_apply, Function.comp_apply]
      congr 1
      apply Fin.ext
      change (π t).1 - (2 * k) / 2 =
        (π (Sᶜ.orderIsoOfFin (hcard_compl S hS) ((Sᶜ.orderIsoOfFin (hcard_compl S hS)).symm ⟨t, by simpa using ht⟩)).1).1 - (2 * k) / 2
      rw [(Sᶜ.orderIsoOfFin (hcard_compl S hS)).apply_symm_apply]
  ext x y
  simp only [reducedDensityFirst, hcomp]
  rw [cfgR.sum_comp (fun w => cutMat S hS (x ∘ eL) w * star (cutMat S hS (y ∘ eL) w))]
  have hAxy := congrFun (congrFun (hAll S hS) (x ∘ eL)) (y ∘ eL)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, maximallyMixed_apply] at hAxy
  rw [hAxy, maximallyMixed_apply]
  have hiff : (x ∘ eL = y ∘ eL) ↔ x = y := by
    constructor
    · intro hxy; funext i; simpa using congrFun hxy (eL.symm i)
    · intro hxy; rw [hxy]
  simp only [hiff, card_config, hm_eq]
