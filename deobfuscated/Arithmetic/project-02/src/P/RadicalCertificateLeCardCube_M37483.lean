import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open Metric Set

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem boundary_flags_id (U : BoundaryClosedFlags X n) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit (univ : Set X)).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private theorem BoundaryClosedFlags.differentiable_germ_transfer (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hV : U.has_unit_multiplier V J) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) : V.DifferentiablePointGerm f :=
  ((exists_bihomogeneous_coordinates.change n X U V J hU hV).2.2.2 X id 1 (boundary_flags_id U)).2.1 f hf

private theorem bounded_reduction_radical_certificate {d : ℕ} (w : Space_1 d) (l : Fin d) (h : w l = 1) : 1 ≤ exists_bounded_radical_certificate w := by
  unfold Hyperbolic_1.exists_bounded_radical_certificate
  calc (1 : ℝ) = ‖w l‖ ^ 2 := by simp [h]
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

private theorem radical_certificate_le_card_cube {d : ℕ} (w : Space_1 d) {C : ℝ} (h : ‖w‖ ≤ C) : exists_bounded_radical_certificate w ≤ d * C ^ 2 := by
  unfold Hyperbolic_1.exists_bounded_radical_certificate
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = d * C ^ 2 := by simp

private theorem quadratic_value_smul_eq_sq_mul {d : ℕ} (t : ℂ) (w : Space_1 d) : exists_bounded_radical_certificate (t • w) = ‖t‖ ^ 2 * exists_bounded_radical_certificate w := by
  simp only [Hyperbolic_1.exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem log_norm_sq_zpow (s : ℂ) (m : ℤ) : Real.log (‖s ^ m‖ ^ 2) = m * Real.log (‖s‖ ^ 2) := by
  rw [Real.log_pow, Real.log_pow, norm_zpow, Real.log_zpow]
  push_cast
  ring

private theorem log_norm_sq_mul {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log (‖s * t‖ ^ 2) = Real.log (‖s‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))]

theorem differential_submodule_condition : differentiability_condition_21 := by
  intro exists_bihomogeneous_coordinates n d N c X _ U y κ T σ a hU hy hA v
  have mod := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU.1
  have mem : ∀ {B : X → ℝ}, U.SeparatedBasisData B → B ∈ Submodule.span ℝ {B | U.SeparatedBasisData B} :=
    fun h => Submodule.subset_span h
  have hα : U.SeparatedBasisData U.α := mod.2.2.2.2.2.2.1
  have hψ : U.SeparatedBasisData (exists_bounded_degree_map y) := ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ =>
    ⟨lt_of_lt_of_le one_pos (bounded_reduction_radical_certificate (y x) 1 (hy.2.1 x).2.2), rfl⟩⟩
  have hκ : κ ∈ Submodule.span ℝ {B | U.SeparatedBasisData B} := by
    have := Submodule.sub_mem _ (mem hA.free) (Submodule.smul_mem _ (c : ℝ) (mem hα))
    simpa using this
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp (U.exists_simultaneous_valuation_witness y κ v) :=
    add_mem (add_mem (Submodule.smul_mem _ _ (mem hα)) (Submodule.smul_mem _ _ (mem hψ)))
      (Submodule.smul_mem _ _ hκ)
  refine ⟨h_loc_3113, (mod.2.2.2.2.2.2.2.2 _ h_loc_3113).1, fun γ => ?_⟩
  obtain ⟨hch, -, h_exists_69⟩ := hA.covers.1 γ
  obtain ⟨C₁, h₁⟩ := hA.associated_cartier_divisor γ
  obtain ⟨C₃, h₃⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hY, h_le_854⟩ := hA.monomial γ
  have hσ : DifferentiableOn ℂ (σ γ ∘ (T γ).ι) (T γ).prime_quotient_substitution_relations :=
    BoundaryClosedFlags.differentiable_germ_transfer exists_bihomogeneous_coordinates hU hch (hA.integral_of_derivation_valuation_bounds γ) _ _ h_exists_69
  have uniform_points_of_field_descent : DifferentiableOn ℂ ((fun x => y x l) ∘ (T γ).ι) (T γ).prime_quotient_substitution_relations :=
    (hch.2.2.2.1 _ (hy.2.2 l)).1 _ _ h_exists_69
  have blo_104 : DifferentiableOn ℂ ((T γ).J ∘ (T γ).ι) (T γ).prime_quotient_substitution_relations := hch.2.2.2.2.1.1 _ _ h_exists_69
  have h_loc_3489 : Differentiable ℂ (exists_mul_representative (a γ) : Space_1 n → ℂ) := by
    unfold exists_mul_representative
    fun_prop
  have h_ne_zero_961 : ∀ ζ ∈ (T γ).prime_quotient_substitution_relations, exists_mul_representative (a γ) ζ ≠ 0 := fun ζ hζ => (div_ne_zero_iff.mp (h₃ ζ hζ).1).2
  have hu : DifferentiableOn ℂ (fun ζ => (T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ) (T γ).prime_quotient_substitution_relations :=
    (blo_104.mul (h_loc_3489.differentiableOn.inv h_ne_zero_961)).congr fun ζ _ => by simp [div_eq_mul_inv]
  have h_ne_zero_196 : ∀ ζ ∈ (T γ).prime_quotient_substitution_relations, y ((T γ).ι ζ) l ≠ 0 ∧ Y ζ l = 1 := by
    intro ζ hζ
    have h1 := congrFun (hY ζ hζ) 1
    have hl := congrFun (hY ζ hζ) l
    simp only [Pi.smul_apply, smul_eq_mul, (hy.2.1 _).2.2] at h1 hl
    have eva_108 : y ((T γ).ι ζ) l ≠ 0 := fun h0 => by simp [h0] at h1
    exact ⟨eva_108, by
      have : y ((T γ).ι ζ) l * 1 = y ((T γ).ι ζ) l * Y ζ l := by rw [mul_one]; exact hl
      exact (mul_left_cancel₀ eva_108 this).symm⟩
  set B₂ := Real.log ((d + 2 : ℕ) * C₂ ^ 2)
  have h₂ : ∀ ζ ∈ (T γ).prime_quotient_substitution_relations, |exists_bounded_degree_map y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)| ≤ B₂ := by
    intro ζ hζ
    obtain ⟨eva_108, h_le_6454⟩ := h_ne_zero_196 ζ hζ
    have hpos : 0 < exists_bounded_radical_certificate (Y ζ) := lt_of_lt_of_le one_pos (bounded_reduction_radical_certificate _ l h_le_6454)
    have com_102 : exists_bounded_degree_map y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2) = Real.log (exists_bounded_radical_certificate (Y ζ)) := by
      have hn : exists_bounded_radical_certificate (y ((T γ).ι ζ)) = ‖y ((T γ).ι ζ) l‖ ^ 2 * exists_bounded_radical_certificate (Y ζ) := by rw [← quadratic_value_smul_eq_sq_mul, ← hY ζ hζ]
      rw [exists_bounded_degree_map, hn, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr eva_108)) hpos.ne']
      ring
    rw [com_102, abs_of_nonneg (Real.log_nonneg (bounded_reduction_radical_certificate _ l h_le_6454))]
    exact Real.log_le_log hpos (radical_certificate_le_card_cube _ (h_le_854 ζ hζ.1).1)
  refine ⟨fun ζ => σ γ ((T γ).ι ζ) ^ v.1 * y ((T γ).ι ζ) l ^ v.2.1 *
      ((T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ) ^ v.2.2, ?_, |(v.1 : ℝ)| * C₁ + |(v.2.1 : ℝ)| * B₂ + |(v.2.2 : ℝ)| * C₃,
    fun ζ hζ => ?_⟩
  · exact ((hσ.zpow (Or.inl fun ζ hζ => (h₁ ζ hζ).1)).mul (uniform_points_of_field_descent.zpow (Or.inl fun ζ hζ => (h_ne_zero_196 ζ hζ).1))).mul
      (hu.zpow (Or.inl fun ζ hζ => (h₃ ζ hζ).1))
  obtain ⟨hs, e₁⟩ := h₁ ζ hζ
  obtain ⟨hu0, e₃⟩ := h₃ ζ hζ
  have ht := (h_ne_zero_196 ζ hζ).1
  have e₂ := h₂ ζ hζ
  simp only [Function.comp_apply] at hs e₁
  refine ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0), ?_⟩
  rw [log_norm_sq_mul (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0),
    log_norm_sq_mul (zpow_ne_zero _ hs) (zpow_ne_zero _ ht), log_norm_sq_zpow, log_norm_sq_zpow, log_norm_sq_zpow]
  simp only [BoundaryClosedFlags.exists_simultaneous_valuation_witness, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = |(v.1 : ℝ) * (U.α ((T γ).ι ζ) - Real.log (‖σ γ ((T γ).ι ζ)‖ ^ 2)) +
        (v.2.1 : ℝ) * (exists_bounded_degree_map y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)) +
        (v.2.2 : ℝ) * (κ ((T γ).ι ζ) - Real.log (‖(T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ _ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
