import P.ExistsSIntegerToValuationSubring_M63483
import P.ResidueCongrMul_M48459
import P.AevalSubstitution_M45523
import P.AbsIntCastLe_M60546
import P.EffectiveFormBoundMono_M06258
import P.MapEvalNestedMvPolynomial_M87488

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1
open w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel (arithmetic_polynomial_condition_proved)
open w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel.FieldTuple (aeval_substitution map_polynomial_substitution_3 valuation_eval_congr)
open w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel.ArithmeticPolynomials_7
  (coordinate_condition_subst_1 bounded_field_coordinates_of_specialization arithmetic_tuple_bound_mono)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)
open Height

namespace arithmetic_polynomial_bound_24

attribute [-instance] HahnSeries.powerSeriesAlgebra

def power_series_range_equiv (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def laurent_series_point (k : Type) [Field k] : FieldValuedPoint (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (power_series_range_equiv k).symm.toRingHom

variable {k : Type} [Field k]

theorem power_series_residue_eq_constant_coeff (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (laurent_series_point k).A ∧
      (laurent_series_point k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (laurent_series_point k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (laurent_series_point k).A) = power_series_range_equiv k f := rfl
  simp only [FieldValuedPoint.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((power_series_range_equiv k).symm (power_series_range_equiv k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem laurent_constant_residue (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (laurent_series_point k).A ∧
      (laurent_series_point k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using power_series_residue_eq_constant_coeff (PowerSeries.C r)

theorem map_aeval_eq_aeval_comp {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem power_series_cast_constant (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem siegel_generator_step_le {b : ℕ} {G G' : ℕ → ℕ} (h : CoprimeSumHypotheses.SiegelGeneratorStep b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, h_le_3110⟩, h_loc_102⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := h_le_3110 y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [power_growth_bound] at h1
    omega
  have local_valuation_transfer_of_variable_family : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have h_loc_21370 : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := h_loc_102 x
  omega

theorem partial_sum_outside_embedding {d : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (wed_100 : coordinate_frame_condition 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = eval_nested_mv_polynomial c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [w_arith.One.pderiv_aeval_sum_inr, aeval_substitution]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := wed_100.2 b i hi
  calc ∑ l, c' b * v b l * eval_nested_mv_polynomial c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, eval_nested_mv_polynomial c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem polynomial_relation_size_estimate {b : ℕ} {G G' : ℕ → ℕ} (exists_square_parameter_configuration : CoprimeSumHypotheses.SiegelGeneratorStep b G G')
    (h_loc_11860 : valuation_extension_polynomial_estimate b G)
    [NumberField k] {d g : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.Pol_100 g) (h_arg_9844 : coordinate_polynomial_relations 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (house_zero_2 : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : Bounded_1 g f) (period_pairing_add_left_1 : aeval a f = 0) (h_loc_11747 : aeval γ f ≠ 0) :
    bounded_field_coordinates (G' g) (G' g * height_1 c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with h_loc_18013
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    power_series_cast_constant
  have h_loc_22559 : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with h_arg_9439
  have hx' : ∀ l, x' l ∈ (laurent_series_point k).A ∧ (laurent_series_point k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact power_series_residue_eq_constant_coeff (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := aeval_substitution (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [map_polynomial_substitution_3, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (house_zero_2 i hi)
    rw [map_zero, map_aeval_eq_aeval_comp ψ hψ] at h
    rw [← key]
    exact h
  have het : polynomial_coordinate_family_condition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    coordinate_condition_subst_1 _ c 𝓛.R x'
      (valuation_eval_congr (laurent_series_point k) c 𝓛.R a x' laurent_constant_residue hx' hzero' h_arg_9844)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, h_loc_15554⟩ := h_loc_11860 g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (bombieri_lang_height_conjecture_1.bounded_rename_of_le hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, map_aeval_eq_aeval_comp ψ h_loc_22559]
  rw [hy] at h_loc_15554
  have hyA := power_series_residue_eq_constant_coeff (aeval γ f)
  have hyv : (laurent_series_point k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, map_aeval_eq_aeval_comp (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact period_pairing_add_left_1
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    h_loc_11747 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := bounded_field_coordinates_of_specialization arithmetic_polynomial_condition_proved (laurent_series_point k) laurent_constant_residue
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv h_loc_15554
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_le_7775 := siegel_generator_step_le exists_square_parameter_configuration g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast h_le_7775
  refine arithmetic_tuple_bound_mono hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * height_1 c := rfl

end arithmetic_polynomial_bound_24

open arithmetic_polynomial_bound_24 in
theorem arithmetic_polynomial_bound_holds_4 : arithmetic_polynomial_bound_24 := by
  intro h_exists_154 b G G' exists_square_parameter_configuration _ h_loc_11860 k _ _ d g N 𝓛 c a v ξ hdb hsize h_arg_9844 htan hξ
  classical
  by_cases hrel : bounded_field_coordinates (G' g) (G' g * height_1 c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, house_zero_2⟩ := h_exists_154 k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) h_arg_9844 (partial_sum_outside_embedding htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra eva_108
  exact hrel (polynomial_relation_size_estimate exists_square_parameter_configuration h_loc_11860 hdb hsize h_arg_9844 γ (fun l => (hγ l).1) house_zero_2 (hξ i)
    hi eva_108)

end w_arith.RelativeForm_1
