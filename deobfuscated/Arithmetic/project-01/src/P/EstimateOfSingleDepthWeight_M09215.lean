import P.NumberFieldCoordinateConditions_M63426
import P.FieldRangeLeOfRatiosGenerate_M81079
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PolynomialSubstitution_6
open MvPolynomial PrimeSpectrum Topology Set
def generic_point_degree_comparison {α : Type} [Zero α] {m : ℕ} (y : Fin m → α) (i : ℕ) : α := if h : i < m then y ⟨i, h⟩ else 0
theorem eval_relative_index {K : Type} [Field K] {m : ℕ} (e : ℕ → K) (y : Fin m → K) :
    (eval₂Hom (ev e) y).comp (ev (rel_index_eq_map_mul_ker (fun i => C (X i)) (generic_point_degree_comparison X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) = ev (rel_index_eq_map_mul_ker e (generic_point_degree_comparison y)) := by
  rw [comp_witt_eval]
  refine congrArg ev (_root_.funext fun n => ?_)
  simp only [Function.comp_apply, rel_index_eq_map_mul_ker, generic_point_degree_comparison]
  split_ifs
  · rw [eval₂Hom_C, ev_variable]
  · rw [eval₂Hom_X']
  · rw [map_zero]
theorem estimate_of_single_depth_weight (φ : OrthogonalTripotentDecomposition) : ∀ n, ∃ s, IsConstructible s ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K), φ.IsSaturated_1 K n e ↔ field_range_le_of_ratios_generate (ev e) ∈ s := by
  induction φ with
  | add => exact fun _ => ⟨_, scaled_depth_weight_lower_bound (X 0 + X 1 - X 2), fun K _ _ e => show e 0 + e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_add, ev_variable, ev_variable, ev_variable, sub_eq_zero]⟩
  | mul => exact fun _ => ⟨_, scaled_depth_weight_lower_bound (X 0 * X 1 - X 2), fun K _ _ e => show e 0 * e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_mul, ev_variable, ev_variable, ev_variable, sub_eq_zero]⟩
  | one => exact fun _ => ⟨_, scaled_depth_weight_lower_bound (X 0 - 1), fun K _ _ e => show e 0 = 1 ↔ ev e _ = 0 by rw [map_sub, map_one, ev_variable, sub_eq_zero]⟩
  | not φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    exact ⟨sᶜ, hs.compl, fun K _ _ e => not_congr (h K e)⟩
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨s', hs', h'⟩ := ih' n
    exact ⟨s ∩ s', hs.inter hs', fun K _ _ e => and_congr (h K e) (h' K e)⟩
  | ex φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨T, rfl⟩ := exists_box_of_constructible hs
    obtain ⟨m, hm⟩ := exists_polynomial_relation_of_finrank_lt T
    refine ⟨_, constructible_image_comap_constant (is_constructible_preimage_comap (ev (rel_index_eq_map_mul_ker (fun i => C (X i)) (generic_point_degree_comparison X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) hs), fun K _ _ e => ⟨fun ⟨e', h'⟩ => ?_, ?_⟩⟩
    · refine ⟨field_range_le_of_ratios_generate (eval₂Hom (ev e) fun i : Fin m => e' i), ?_, ?_⟩
      · rw [mem_preimage, field_range_comp, eval_relative_index]
        refine hm K _ _ (fun i hi => ?_) ((h K _).1 h')
        have : i / 2 < m := (Nat.div_le_self i 2).trans_lt hi
        simp only [rel_index_eq_map_mul_ker, generic_point_degree_comparison, this, dite_true]
      · rw [field_range_comp]
        exact congrArg field_range_le_of_ratios_generate (RingHom.ext fun r => eval₂Hom_C _ _ r)
    · rintro ⟨q, ⟨t, ht, h1, h2⟩, hq⟩
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_nearby_value_with_bounded_finset (ev e) q hq h2
      exact ⟨generic_point_degree_comparison y, (h K _).2 ⟨t, ht, fun p hp => (RingHom.congr_fun (eval_relative_index e y) p).symm.trans (mixed_anticommutator_eq_scaled_delta _ (h1 p hp)), fun z => y2 ((RingHom.congr_fun (eval_relative_index e y) _).trans z)⟩⟩
  | all φ ih =>
    intro n
    choose s hs h using ih
    exact ⟨_, IsConstructible.biInter (finite_Iio n.unpair.2) fun i _ => hs (Nat.pair n.unpair.1 i), fun K _ _ e =>
      (forall₂_congr fun i _ => h _ K e).trans mem_iInter₂.symm⟩
  | exists_polynomial_lift_with_support f r _ _ φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih (f n)
    refine ⟨_, is_constructible_preimage_comap (ev fun i => X (r n i)) hs, fun K _ _ e => (h K _).trans ?_⟩
    rw [mem_preimage, field_range_comp, comp_witt_eval, show (ev e ∘ fun i => X (r n i)) = fun i => e (r n i) from _root_.funext fun i => ev_variable e _]

theorem matrix_intertwines_complexification : estimate_le_of_index_le.polynomial_saturation_criterion_1 := fun φ n => by
  obtain ⟨s, hs, h⟩ := estimate_of_single_depth_weight φ n
  obtain ⟨T, rfl⟩ := exists_box_of_constructible hs
  exact ⟨T, h⟩
end estimate_le_of_index_le.PolynomialSubstitution_6
