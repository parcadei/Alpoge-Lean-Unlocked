import P.SubmoduleLimitModel_M79422
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialSubstitution_4
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

theorem zpow_eq_mul_inv_to_nat {K : Type} [Field K] (a : K) (n : ℤ) : a ^ n = a ^ n.toNat * (a ^ (-n).toNat)⁻¹ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp
  · simp [zpow_neg]

section
variable (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (hK : LocalSectionElimination)
variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}

theorem exists_summable_field_degree_bound (h_loc_22298 : plane_relation_degree_and_genus_bounds) (hC : TranscendentalParameter Γ C) : ∃ g : Γ.P → ℕ, SublatticeShiftAndTailConditions g ∧ ∀ π x, prime_matrix_condition_of_siegel_geometry ℂ (C π x).K ≤ g π := by
  obtain ⟨n, first_factor_relation_of_product, hn⟩ := hC.1
  refine ⟨fun π => n π ^ 2, first_factor_relation_of_product.pow (SublatticeShiftAndTailConditions.const 2), fun π x => ?_⟩
  obtain ⟨G, hG, hd, hz⟩ := hn π x
  exact (h_loc_22298 ℂ (C π x).K (C π x).z G (n π) (C π x).top hG hd hz).2.1

include hT hK

theorem compatible_field_section_zero (hC : TranscendentalParameter Γ C) : compatible_field_section Γ C fun _ _ => 0 :=
  compatible_field_section.congr (hK.const hC hT.zero) fun _ _ => (map_zero _).symm

theorem compatible_field_section_one (hC : TranscendentalParameter Γ C) : compatible_field_section Γ C fun _ _ => 1 :=
  compatible_field_section.congr (hK.const hC hT.one) fun _ _ => (map_one _).symm

theorem compatible_section_nat_cast (hC : TranscendentalParameter Γ C) {n : Γ.P → ℕ} (first_factor_relation_of_product : SublatticeShiftAndTailConditions n) : compatible_field_section Γ C fun π _ => (n π : (C π _).K) :=
  compatible_field_section.congr (hK.const hC (hT.nat first_factor_relation_of_product)) fun _ _ => (map_natCast _ _).symm

theorem compatible_section_sub (hC : TranscendentalParameter Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) (hψ : compatible_field_section Γ C ψ) :
    compatible_field_section Γ C fun π x => φ π x - ψ π x :=
  compatible_field_section.congr (hK.add hC hφ (hK.mul hC (hK.const hC (hT.neg hT.one)) hψ)) fun _ _ => by simp [sub_eq_add_neg]

theorem compatible_section_div (hC : TranscendentalParameter Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) (hψ : compatible_field_section Γ C ψ) :
    compatible_field_section Γ C fun π x => φ π x / ψ π x :=
  compatible_field_section.congr (hK.mul hC hφ (hK.inv hC hψ)) fun _ _ => div_eq_mul_inv _ _

theorem compatible_field_section_smul (hC : TranscendentalParameter Γ C) {a : ∀ π, Γ.X π → ℂ} {φ : ∀ π x, (C π x).K} (ha : scalar_family_condition Γ a) (hφ : compatible_field_section Γ C φ) :
    compatible_field_section Γ C fun π x => a π x • φ π x :=
  compatible_field_section.congr (hK.mul hC (hK.const hC ha) hφ) fun _ _ => Algebra.smul_def _ _

omit hT in
theorem analytic_section_compatibility {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : TranscendentalParameter Γ C) (cartan_sum_bracket_generators : SublatticeShiftAndTailConditions e)
    (hb : ∀ π x f, R π x f → ∃ f', frobenius_filtration_independence_bound ℂ f' ≤ e π ∧ R π x f') (hR : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) f,
      compatible_field_section Γ' (ρ.transcendental_second_coordinate C) f → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : matrix_abs_value Γ fun π x => ∃ f, R π x f :=
  matrix_abs_value.congr (hK.ex (W := fun _ => Unit) (R := fun π x f => R π x (f ())) e hC cartan_sum_bracket_generators
    (fun π x f h => let ⟨f', h1, h2⟩ := hb π x _ h; ⟨fun _ => f', fun _ => h1, h2⟩)
    fun Γ' ρ f hf => hR Γ' ρ (fun π x => f π x ()) (coordinate_family_compatible.pullback_of_parameter_condition hf (Hom.exists_root_reflection_matrix Γ') fun _ => ()))
    fun _ _ => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

omit hT in
include hD in
theorem compatible_section_pullback {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : TranscendentalParameter Γ C) (cartan_sum_bracket_generators : SublatticeShiftAndTailConditions e)
    (hb : ∀ π x, (∀ f, frobenius_filtration_independence_bound ℂ f ≤ e π → R π x f) → ∀ f, R π x f) (hR : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) f,
      compatible_field_section Γ' (ρ.transcendental_second_coordinate C) f → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : matrix_abs_value Γ fun π x => ∀ f, R π x f :=
  matrix_abs_value.congr (hD.not (analytic_section_compatibility hK (R := fun π x f => ¬R π x f) e hC cartan_sum_bracket_generators
    (fun π x f h => by_contra fun hn => h (hb π x (fun f' hf' => by_contra fun h' => hn ⟨f', hf', h'⟩) f))
    fun Γ' ρ f hf => hD.not (hR Γ' ρ f hf))) fun _ _ => not_exists_not.symm

end
end PolynomialSubstitution_4
end w_arith.EffectiveForm_1

