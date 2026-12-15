import P.PointedExtensionBound_M42888
import P.ExistsExponentialCountingParameters_M17083
import P.ExistsIntertwiningEquiv_M00885

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialExpressionBound
open Matrix MvPolynomial Filter Topology finite_scale_index.H
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (ultrafilter_limit_condition)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)

theorem translated_expression_bound : number_field_valuation_condition_10 := fun lim h0 dq map_ring_bifiltration_exp_mul_exp analytic_invariant_function_property plus norm_kronecker_eq_mul derivation_of_leibniz_1 S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : complex_coordinate_condition D.n ℝ) (k : Equ_100) (_ : NumberField k) (R : ℝ), C.GeneratedFunctionAlgebra k y ∧ measure_regular_on C k y R ∧
      ¬ C.arithmetic_point_condition k y ((finrank ℚ k + 2) ^ m * (R + 1)) :=
    fun m => by_contra fun n => h ⟨m, fun y k exists_extension_matrix_data R a b => by_contra fun c => n ⟨y, k, exists_extension_matrix_data, R, a, b, c⟩⟩
  choose y k exists_extension_matrix_data R hi hr hh using h'
  have local_pair_relation : ∀ m, 0 ≤ R m := fun m => by simpa using hr m ∅ (by simp)
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ Alg_100 (hyperfilter ℕ) (fun m => exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) algebraic_numbers_countable_3).1
  obtain ⟨p, hp, p1, rfl⟩ := exists_nonvanishing_frame_point C dq (fun m => (hi m).1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, exists_preimage_of_mem_degree_zero, lv, p0, bas, analytic_germ_comparison_1⟩ := plus D C p hp c₁ p1
  obtain ⟨x, exists_square_decomposition_of_quartic, hx⟩ := lift C lim norm_kronecker_eq_mul n hp p1 l exists_preimage_of_mem_degree_zero lv p0
  obtain ⟨c, hc⟩ := derivation_of_leibniz_1 D C M _ 𝒜 lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : Equ_100 // NumberField k'}, (∀ j, weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @field_height_constant k'.1 k'.2 + finrank ℚ k'.1 ≤ (finrank ℚ (k m) + 2) ^ c * (R m + 1) := hx.mono fun m b =>
    let ⟨k', h_arg_2119, u⟩ := hc (y m) (k m) (R m) (hi m) (hr m) (x m) b.1 b.2.2 c₀
    ⟨⟨k', h_arg_2119⟩, u⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) ∧
      (@field_height_constant (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) ≤ (1 / 2) ^ (m - (c + 1)) := by
    filter_upwards [hk, n, Nat.hyperfilter_le_atTop (eventually_ge_atTop (c + 1))] with m evr_100 blm_100 def_100
    have := local_pair_relation m
    exact exists_exponential_counting_parameters (local_pair_relation m) (not_le.1 fun b => hh m (submodule_polynomial_base_change h0 map_ring_bifiltration_exp_mul_exp (hi m) blm_100 (by positivity) b)) def_100 evr_100.2
  have pos : ∀ m, 0 < max 1 (complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : is_admissible_matrix.galois_equivariant_correspondence_growth.NumberFieldUltrafilterData := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@field_height_constant_nonneg_2 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp (tendsto_sub_atTop_nat (c + 1))).mono_left
        Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have spe_100 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m evr_100 blm_100
    exact funext fun i => (congrFun evr_100 _).symm.trans ((exists_intertwining_equiv C exists_preimage_of_mem_degree_zero c₀ (x m) i).trans (congrFun blm_100.2.1 i))
  have key := analytic_invariant_function_property T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (ultrafilter_limit_congr_1 exists_square_decomposition_of_quartic hw) bas ⟨c₁, (exists_intertwining_equiv C exists_preimage_of_mem_degree_zero c₀ p c₁).trans (div_self p1)⟩ analytic_germ_comparison_1
    (1 / 2) one_half_pos
  · obtain ⟨m, evr_100, blm_100, def_100⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (spe_100.and e2)).exists
    replace evr_100 : complex_vector_height (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m))) := evr_100
    rw [blm_100, max_eq_right def_100.1] at evr_100
    linarith [def_100.1]
  refine (spe_100.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact pointed_extension_bound h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

end finite_scale_index.Z.PolynomialExpressionBound
