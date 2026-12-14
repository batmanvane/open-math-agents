import OMAReductions.R_wp_spectral_gap_conjecture_R1_H1_R1

/-! Explicit p = 5 Lubotzky–Phillips–Sarnak Golden-Gate pair in SU(2) with positive product Haar measure on open neighborhoods. -/

open Filter MeasureTheory Matrix OMA.S_wp_spectral_gap_conjecture

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R1_H1_R1.H1 := by
  let s : ℂ := Real.sqrt 5
  have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs2 : s * s = 5 := by
    dsimp [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsc : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 + 2 * Complex.I) / s, 0; 0, (1 - 2 * Complex.I) / s]
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1 / s, 2 / s; -2 / s, 1 / s]
  have hM₀ : M₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₀, Matrix.mul_apply, Fin.sum_univ_two, hsc, map_ofNat]
      all_goals field_simp [hs0]; linear_combination -hs2 - 4 * hI2
    · simp [M₀, Matrix.det_fin_two]; field_simp [hs0]; linear_combination -hs2 - 4 * hI2
  have hM₁ : M₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₁, Matrix.mul_apply, Fin.sum_univ_two, hsc, map_ofNat]
      all_goals (field_simp [hs0]; simp only [sq, hs2]; ring)
    · simp [M₁, Matrix.det_fin_two]; field_simp [hs0]; linear_combination -hs2
  let U₀ : Fin 2 → SU2 := ![⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩]
  refine ⟨U₀, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp only [U₀, Matrix.cons_val_zero, Matrix.cons_val_one, Submonoid.coe_mul,
      M₀, M₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add] at h01
    have h4 : (4 : ℂ) * Complex.I = 0 := by
      have := congrArg (· * (s * s)) h01
      field_simp [hs0] at this; linear_combination this
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero h4
  · simp [U₀, M₀, s]
  · simp [U₀, M₁, s]
  · intro μ hHaar hProb O hO hU₀
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hO U₀ hU₀
    let V : Fin 2 → Set SU2 := fun i => if i ∈ I then u i else Set.univ
    have hVsub : Set.univ.pi V ⊆ O := fun x hx =>
      hsub fun i hi => by have := hx i (Set.mem_univ i); rwa [show V i = u i from if_pos hi] at this
    have hpos : ∀ i : Fin 2, 0 < μ (V i) := fun i => by
      by_cases hi : i ∈ I
      · simpa [V, hi] using (hu i hi).1.measure_pos μ ⟨U₀ i, (hu i hi).2⟩
      · simp [V, hi]
    calc (0 : ENNReal) < μ (V 0) * μ (V 1) := ENNReal.mul_pos (hpos 0).ne' (hpos 1).ne'
      _ = ∏ i : Fin 2, μ (V i) := (Fin.prod_univ_two fun i => μ (V i)).symm
      _ = (Measure.pi (fun _ : Fin 2 => μ)) (Set.univ.pi V) := (Measure.pi_pi _ _).symm
      _ ≤ (Measure.pi (fun _ : Fin 2 => μ)) O := measure_mono hVsub

end
