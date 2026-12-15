module
public import P.PowMulMemOfSpanMulLe_M56310
import P.TauPos_M33526

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

variable {R : UltrafilterScale} {δ : ℝ} {a b c : ℕ → ℕ} (h : CoprimeTripleSequence R δ a b c) {k : subgroup_set_condition} (hk : k.WeightParameterBounds)
  (ha : (PadicComplexValuation.fin a).depth R < k.residue_mass) (F : ThreeColorScaleFamily R k.r₀ a b c)

private def ultrafilter_prime_condition (R : UltrafilterScale) (t : ℝ≥0) (u : prime_measure_index_1) : Prop :=
  R.finite_family_count_condition u ∧ R.hom_100 (fun i => Real.log (max 1 |(u i : ℝ)|)) < t

private theorem log_bound_at_zero {t : ℝ≥0} (ht : 0 < t) : ultrafilter_prime_condition R t 0 := by
  simpa [ultrafilter_prime_condition] using small_range_of_coordinate_lift R (τ := fun _ => t) (fun _ => ht) 0 0

include h in
private theorem growth_bound_of_depth_lt {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : (PadicComplexValuation.fin u).depth R < t) :
    ultrafilter_prime_condition R t (algebraic_relation_of_cofinite_specializations u) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.finite_valuation_depth_eq hu
  exact ⟨h₁, h₂ ▸ ht⟩

include h in
private theorem log_bound_of_half_lt {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : 1 / 2 < t) :
    ultrafilter_prime_condition R t (algebraic_relation_of_cofinite_specializations u) :=
  growth_bound_of_depth_lt h hu ((h.finite_valuation_depth_eq hu).2.2.1.trans_lt (by exact_mod_cast ht))

include h in
private theorem triple_entry_pos_le (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have h₁ := h.pos i
  have h₂ := h.add i
  fin_cases v <;> simp <;> omega

include h in
private theorem scale_separation_exp_le (f : F.ι) :
    (∀ i, 0 < F.u f i ∧ F.u f i ≤ c i) ∧ ∀ i, 0 < F.u' f i ∧ F.u' f i ≤ c i := by
  have key : ∀ i, 0 < F.u f i ∧ F.u f i ≤ c i ∧ 0 < F.u' f i ∧ F.u' f i ≤ c i := fun i => by
    obtain ⟨wed_100, hc⟩ := triple_entry_pos_le h (F.v f) i
    rw [F.eq f i] at wed_100 hc
    have he : F.e f ≠ 0 := by have := (F.he f).1; omega
    have hu' := Nat.pos_of_mul_pos_left wed_100
    have hu := Nat.pos_of_mul_pos_right wed_100
    exact ⟨Nat.pos_of_ne_zero fun h₀ => by simp [h₀, he] at hu,
      (Nat.le_self_pow he _).trans ((Nat.le_mul_of_pos_right _ hu').trans hc), hu', (Nat.le_mul_of_pos_left _ hu).trans hc⟩
  exact ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2⟩

private theorem log_bound_of_coordinate_estimates {k : subgroup_set_condition} {x : WittCoordinateLift prime_measure_index_1} (h₀ : ultrafilter_prime_condition R k.residue_mass (x 0)) (h₁ : ultrafilter_prime_condition R k.theta_sign_exponent (x 1))
    (h₂ : ultrafilter_prime_condition R k.residue_mass (x 2)) (h₃ : ultrafilter_prime_condition R k.theta_sign_exponent (x 3)) (h₄ : ultrafilter_prime_condition R 1 (x 4)) (h₅ : ultrafilter_prime_condition R 1 (x 5))
    (h₆ : ultrafilter_prime_condition R (3 / 2) (x 6)) : SmallRangeSequence R k.τ x := by
  intro l
  fin_cases l
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

include h hk ha in
theorem small_range_mixed_monomial : SmallRangeSequence R k.τ (z₁ a b) ∧ SmallRangeSequence R k.τ (z₂ a b) ∧ (∀ f, SmallRangeSequence R k.τ (valuation_subring_coordinate_criterion a b (F.u f) (F.u' f))) ∧
    ∀ v, SmallRangeSequence R k.τ (mixed_monomial_coordinate a b (![a, b, c] v)) := by
  have hA : ultrafilter_prime_condition R k.residue_mass (algebraic_relation_of_cofinite_specializations a) := growth_bound_of_depth_lt h (triple_entry_pos_le h 0) ha
  have hB : ultrafilter_prime_condition R k.theta_sign_exponent (algebraic_relation_of_cofinite_specializations b) := log_bound_of_half_lt h (triple_entry_pos_le h 1) hk.theta_sign_exponent.1
  have hb : 0 < k.theta_sign_exponent := lt_trans (by norm_num) hk.theta_sign_exponent.1
  refine ⟨log_bound_of_coordinate_estimates hA hB (log_bound_at_zero hk.residue_mass.1) (log_bound_at_zero hb) (log_bound_at_zero one_pos) (log_bound_at_zero one_pos)
      (log_bound_at_zero (by norm_num)), log_bound_of_coordinate_estimates hA hB hA hB (log_bound_at_zero one_pos) (log_bound_at_zero one_pos)
      (log_bound_at_zero (by norm_num)), fun f => ?_, fun v => ?_⟩
  · obtain ⟨hu, hu'⟩ := scale_separation_exp_le h F f
    exact log_bound_of_coordinate_estimates hA hB (log_bound_at_zero hk.residue_mass.1) (log_bound_at_zero hb) (log_bound_of_half_lt h hu (by norm_num))
      (log_bound_of_half_lt h hu' (by norm_num)) (log_bound_of_half_lt h hu (by norm_num))
  · exact log_bound_of_coordinate_estimates hA hB hA hB (log_bound_at_zero one_pos) (log_bound_at_zero one_pos) 
      (log_bound_of_half_lt h (triple_entry_pos_le h v) (by norm_num))

private theorem product_box_condition_iff {α : Type} {q : α → Prop} {x y : BoundedLatticePairs α} : (x ⊔ y).box_parametrization_principle q ↔ x.box_parametrization_principle q ∧ y.box_parametrization_principle q := Iff.rfl

private theorem polynomial_pairs_induction {P : finite_family (WittCoordinateLift prime_measure_index_1) → Prop} (h₁ : ∀ f, 0 < k.g (F.e f) → ∀ q ∈ k.scale_family_coordinate_list F f, P q)
    (h₂ : ∀ v, ∀ q ∈ k.indexed_witt_list a b c v, P q) : ∀ q ∈ k.encard_bounded_polynomial_pairs_le F, P q := by
  intro q hq
  simp only [subgroup_set_condition.encard_bounded_polynomial_pairs_le, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with (⟨f, ⟨-, hf⟩, hq⟩ | hq) | hq
  exacts [h₁ f hf q hq, h₂ 1 q hq, h₂ 2 q hq]

include h hk ha in
theorem exists_affine_small_boxes : ∀ q ∈ k.valuation_specialization a b :: k.encard_bounded_polynomial_pairs_le F,
    (q.1.box_parametrization_principle fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R k.τ) ∧ q.2.box_parametrization_principle fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R k.τ := by
  obtain ⟨h₁, h₂, hf, wed_100⟩ := small_range_mixed_monomial h hk ha F
  have hθ := hk.θ.le
  have reweight_variable_family : ∀ {z T θ}, SmallRangeSequence R k.τ z → T.Nonempty → 0 ≤ θ →
      (BoundedLatticePairs.atom (SevenIndexConstraint.t z T θ)).box_parametrization_principle fun x : SevenIndexConstraint (WittCoordinateLift prime_measure_index_1) => x.AffineRelationSystem ∧ x.SmallRangeSequence R k.τ :=
    fun hz hT hθ => (BoundedLatticePairs.atom_satisfies_iff _ _).2 ⟨⟨hT, hθ⟩, hz⟩
  have hH : (k.h : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1))).box_parametrization_principle fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R k.τ :=
    (BoundedLatticePairs.atom_satisfies_iff _ _).2 ⟨subgroup_set_condition.weyl_constraint_affine_relations hθ, trivial⟩
  have hU := Finset.univ_nonempty (α := Fin 7)
  refine List.forall_mem_cons.2 ⟨⟨reweight_variable_family h₂ hU hθ, hk.exists_small_affine_system R hk.second_box_parametrization⟩, polynomial_pairs_induction F (fun f _ q hq => ?_) (fun v q hq => ?_)⟩
  · simp only [subgroup_set_condition.scale_family_coordinate_list, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨reweight_variable_family h₁ valuation_extensions_nonempty (by linarith), product_box_condition_iff.2 ⟨reweight_variable_family (hf f) valuation_extensions_nonempty (by linarith), hH⟩⟩
    · exact ⟨reweight_variable_family (hf f) valuation_extensions_nonempty (by linarith), hk.exists_small_affine_system R (hk.box_parametrization_affine_relations _ _)⟩
    · exact ⟨reweight_variable_family (hf f) valuation_extensions_nonempty (by linarith), reweight_variable_family (hf f) (Finset.singleton_nonempty _) (by linarith)⟩
  · simp only [subgroup_set_condition.indexed_witt_list, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨reweight_variable_family h₂ hU hθ, product_box_condition_iff.2 ⟨reweight_variable_family (wed_100 v) hU (by linarith), hH⟩⟩
    · exact ⟨reweight_variable_family (wed_100 v) hU (by linarith), product_box_condition_iff.2 ⟨reweight_variable_family h₁ valuation_extensions_nonempty (by linarith), hH⟩⟩
    · exact ⟨reweight_variable_family (wed_100 v) hU (by linarith), hk.exists_small_affine_system R (hk.coordinate_constraint_box_parametrization v)⟩
    · exact ⟨reweight_variable_family (wed_100 v) hU (by linarith), reweight_variable_family (wed_100 v) (Finset.singleton_nonempty _) (by linarith)⟩

variable {D : prime_residue_space} {p : ℕ} [Fact p.Prime] {N : ℝ} (hF : k.WittCoordinateRelations D p N) (i : ℕ)

include h hk hF in
private theorem residue_distance_zero_of_positive_weight (f : F.ι) (hf : 0 < k.g (F.e f)) : ∀ q ∈ k.scale_family_coordinate_list F f,
    D p k.n N (q.1.map (SevenIndexConstraint.map (exists_residue_specialization i _))) (q.2.map (SevenIndexConstraint.map (exists_residue_specialization i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [subgroup_set_condition.scale_family_coordinate_list, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hF.compatible_on_low_coordinates _ _ tendsto_of_flat_valuation_transfer tendsto_of_flat_valuation_transfer _ subset_rfl
      (fun l _ hl => by simp only [exists_residue_specialization, first_tuple_eq_coordinate a b (F.u f) (F.u' f) hl]) (by linarith)
  · show D p k.n N (.atom (.t (exists_residue_specialization i _ (valuation_subring_coordinate_criterion a b (F.u f) (F.u' f))) tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)))
      ((up prime_measure_index_1 (k.a (F.v f) (F.e f))).map (SevenIndexConstraint.map (exists_residue_specialization i _))) = 0
    rw [map_residue_lift, signature_residue_coordinate i _ (h.add i) (F.eq f i), show 3 * k.θ + k.θ = 4 * k.θ by ring]
    exact hF.atom_derivative_eq_zero (F.v f, F.e f) (subgroup_set_condition.mem_types_of_weight_pos (F.he f) hf) _
  · exact hF.free _ _ {6} tendsto_of_flat_valuation_transfer _ (by decide) (fun _ _ => rfl) (by linarith)

include h hk hF in
private theorem residue_distance_zero_on_triples (v : Fin 3) : ∀ q ∈ k.indexed_witt_list a b c v,
    D p k.n N (q.1.map (SevenIndexConstraint.map (exists_residue_specialization i _))) (q.2.map (SevenIndexConstraint.map (exists_residue_specialization i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [subgroup_set_condition.indexed_witt_list, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hF.compatible_on_low_coordinates _ _ _ _ _ subset_rfl
      (fun l _ hl => by simp only [exists_residue_specialization, second_tuple_eq_mixed a b (![a, b, c] v) hl]) hθ
  · exact hF.compatible_on_low_coordinates _ _ tendsto_of_flat_valuation_transfer _ _ (Finset.subset_univ _)
      (fun l hl h4 => by simp only [exists_residue_specialization, mixed_eq_first_tuple a b (![a, b, c] v) hl h4]) (by linarith)
  · show D p k.n N (.atom (.t (exists_residue_specialization i _ (mixed_monomial_coordinate a b (![a, b, c] v))) Finset.univ (k.θ + k.θ)))
      ((up prime_measure_index_1 (k.d v)).map (SevenIndexConstraint.map (exists_residue_specialization i _))) = 0
    rw [map_residue_lift, residue_mixed_pair_lift i _ (h.add i) v, show k.θ + k.θ = 2 * k.θ by ring]
    exact hF.atom_eval_eq_zero v _
  · exact hF.free _ _ {6} _ _ (Finset.subset_univ _) (fun _ _ => rfl) (by linarith)

include h hk hF in
theorem residue_distance_zero_on_pairs : ∀ q ∈ k.encard_bounded_polynomial_pairs_le F,
    D p k.n N (q.1.map (SevenIndexConstraint.map (exists_residue_specialization i _))) (q.2.map (SevenIndexConstraint.map (exists_residue_specialization i _))) = 0 :=
  polynomial_pairs_induction F (fun f hf => residue_distance_zero_of_positive_weight h hk F hF i f hf) (fun v => residue_distance_zero_on_triples h hk hF i v)

private theorem is_unit_cast_prime_power {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : IsUnit (x : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime x (p ^ n)).2
    (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)).symm

include h hF in
theorem normalized_ratio_le_residue_distance (hb : ¬ p ∣ b i) (hc : ¬ p ∣ c i) : k.normalized_coordinate_ratio ≤
    D p k.n N ((k.valuation_specialization a b).1.map (SevenIndexConstraint.map (exists_residue_specialization i _))) ((k.valuation_specialization a b).2.map (SevenIndexConstraint.map (exists_residue_specialization i _))) := by
  show k.normalized_coordinate_ratio ≤ D p k.n N (.atom (.t (exists_residue_specialization i _ (z₂ a b)) Finset.univ k.θ)) ((up prime_measure_index_1 k.k₂).map (SevenIndexConstraint.map (exists_residue_specialization i _)))
  rw [map_residue_lift, residue_second_tuple]
  have hab : (a i : ZMod (p ^ k.n)) + b i = (c i : ℕ) := by rw [← h.add i]; push_cast; rfl
  exact hF.unit_add_condition _ _ (is_unit_cast_prime_power hb k.n) (hab ▸ is_unit_cast_prime_power hc k.n)

end Ari_102.Pri_101
