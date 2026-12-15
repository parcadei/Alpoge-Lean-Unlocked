import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem exists_germ_eval_representation {L : Type} [Infinite L] {p : L → Prop} (h : {c | ¬p c}.Finite) :
    ∃ c : ℕ → L, Function.Injective c ∧ ∀ n, p (c n) :=
  ⟨fun n => h.infinite_compl.natEmbedding _ n, fun _ _ e => (h.infinite_compl.natEmbedding _).injective (Subtype.ext e),
    fun n => not_not.mp (h.infinite_compl.natEmbedding _ n).2⟩

set_option maxHeartbeats 800000 in
theorem finite_place_polynomial_estimate : submodule_group_condition_2 := by
  intro ⟨hC, hA⟩ h_loc_16875 h_loc_24243 h_loc_10133 h_loc_10724 h_loc_6384 h_loc_4534 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy N u hP hm
  have := hx.closed
  have := ht.is_alg_closed_1
  obtain ⟨E, l, hL⟩ := h_loc_10724 L Ω K t x ht hx B hB F y hy
  have hfin := h_loc_6384 L Ω K t x ht hx B hB F y hy E l hL N u hP hm
  have hD := h_loc_4534 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨-, hmul, h_loc_6271⟩ := h_loc_10133 Ω F
  set A := is_algebraic_of_mem_adjoin_1 K ({1, u} : Finset F) with hA'
  have dA : matrix_abs_value L Ω F A := absval_matrix_of_finite_lift (pair_one_admissible u)
  have matrix_bound_le_polynomial_bound : E A = exists_monic_division_degree_bound Ω {1, u} := (hL.cl _ (pair_one_admissible u)).1
  obtain ⟨c, ci, hc⟩ := exists_germ_eval_representation hfin
  choose Z h1 h2 h3 using hc
  have wed_100 : ∀ n n', n ≠ n' → ∀ P ∈ Z n', P.finrank_le_sum_local_contributions 1 (u - algebraic_relation_of_cofinite_specializations Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n))) :=
    fun n n' _ P hP => by
      have : u - algebraic_relation_of_cofinite_specializations Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n)) = u - algebraic_relation_of_cofinite_specializations Ω (c n') := by
        simp only [algebraic_relation_of_cofinite_specializations, map_sub]; ring
      rw [this]; exact Or.inr (h2 n' P hP).1.ge
  have eva_108 : ∀ n n', n ≠ n' → algebraMap L Ω (c n' - c n) ≠ 0 := fun n n' h =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => h (ci e).symm)
  have hdis : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Z := fun s n _ n' _ h => by
    refine Finset.disjoint_left.mpr fun P p1 p2 => eva_108 n n' h (P.constant_eq_zero_of_vanishing hC.field_algebra_condition ?_)
    have := P.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 (Or.inr (h2 n P p1).1.ge) (wed_100 n n' h P p2)
    rwa [sub_sub_cancel] at this
  have hcard : ∀ s : Finset ℕ, ((s.biUnion Z).card : ℤ) = s.card * (exists_monic_division_degree_bound Ω ({1, u} : Finset F)).finrank_adjoin_le_card_of_galois_labels := fun s => by
    rw [Finset.card_biUnion (hdis s)]
    push_cast
    rw [Finset.sum_congr rfl fun n _ => (h1 n).card hC]; simp
  have hδ := (h_loc_6271 u hm).2
  have exists_weighted_homogeneous_monic_relation := hL.deg N hP.1
  have hg : 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ (E N).finrank_adjoin_le_card_of_galois_labels := by have := hP.2; rw [exists_weighted_homogeneous_monic_relation] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, k = (E N).finrank_adjoin_le_card_of_galois_labels.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨eval_sum_eq_zero_map, v1, v2, -, le_mul_pow_succ_of_div_le⟩ := h_loc_24243 Ω F (E N) ((Finset.range k).biUnion Z)
  have finite_sequence_average := hL.size N hP.1
  refine ⟨weighted_subspace_height (exists_rational_shift_diagonal fun P : (Finset.range k).biUnion Z => l N P) ((galois_double_theta_translate Ω (E N)).map eval_sum_eq_zero_map), fun j ν U hI hr => ?_⟩
  obtain ⟨e1, e2⟩ := hL.local_data_add_nsmul hP.1 dA j
  rw [matrix_bound_le_polynomial_bound] at e1
  have integral_exponent_matrix := hP.1.add (dA.local_data_add_nsmul j)
  have hd' : (E (N + (j : ℚ) • A)).finrank_adjoin_le_card_of_galois_labels = (E N).finrank_adjoin_le_card_of_galois_labels + j * (exists_monic_division_degree_bound Ω ({1, u} : Finset F)).finrank_adjoin_le_card_of_galois_labels := by
    rw [e1, CartierDivisor.support_partial_degree_add, rank_multiple_divisor]
  have hP' : AlgebraicCoordinateData L t y B (N + (j : ℚ) • A) := ⟨integral_exponent_matrix, by
    rw [hL.deg _ integral_exponent_matrix, hd']
    have : 0 ≤ j * (exists_monic_division_degree_bound Ω ({1, u} : Finset F)).finrank_adjoin_le_card_of_galois_labels := by positivity
    exact_mod_cast by omega⟩
  obtain ⟨d1, d2⟩ := hD _ hP'
  obtain ⟨d3, analytic_complexity_bound⟩ := d2 ν U hI
  have := hC.field_algebra_condition_18 Ω F (E (N + (j : ℚ) • A))
  have log_104 : U = galois_double_theta_translate Ω (E (N + (j : ℚ) • A)) := Submodule.eq_of_le_of_finrank_eq d3 (by exact_mod_cast hr.trans d1.symm)
  have valuation_bound_of_zero_free_polydisc : ∀ n, ∀ P ∈ Z n, ∀ b, ∀ a ∈ U, b.1 (P.val (a * P.exists_bounded_homogeneous_reduction ^ E N P)) ≤ l N P b * ν b a := fun n P hP b a ha => by
    have := analytic_complexity_bound b a ha P
    rwa [e1, e2, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hP).2.1, smul_zero, add_zero, Pi.mul_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, (h2 n P hP).2.2 b, one_pow, mul_one] at this
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.Ico k (k + j) := ⟨_, rfl⟩
  have sc : s.card = j := by simp [hs]
  obtain ⟨ev, tez_100, twm_100, analytic_tensor_entry, -⟩ := h_loc_24243 Ω F (E (N + (j : ℚ) • A)) (s.biUnion Z)
  have invariant_period_coefficient := analytic_tensor_entry (by rw [hcard, sc, hd']; omega)
  rw [← log_104] at tez_100 twm_100 invariant_period_coefficient
  obtain ⟨g1, g2⟩ := h_loc_16875 L Ω t ht (s.biUnion Z) (fun P => l N P) fun P => finite_sequence_average P
  have shifted_commutator_sandwich_eq_zero := weighted_height_le_kernel_add_image hA ht ev hI.1 (by rw [invariant_period_coefficient]; exact g1) fun b v wed_100 =>
      (weighted_radius_le_iff fun P : s.biUnion Z => finite_sequence_average P.1).mpr fun P => by
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp P.2
    rw [tez_100 v wed_100, e1, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hn).2.1, smul_zero, add_zero]
    exact valuation_bound_of_zero_free_polydisc n P hn b v wed_100
  rw [invariant_period_coefficient, g2, Finset.sum_coe_sort (s.biUnion Z) (fun P => mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l N P b)),
    Finset.sum_biUnion (hdis s), ← Finset.sum_neg_distrib] at shifted_commutator_sandwich_eq_zero
  have mul_106 := Finset.sum_le_sum (s := s) fun n _ => h3 n
  rw [Finset.sum_const, sc, nsmul_eq_mul] at mul_106
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ n ∈ s, (u - algebraic_relation_of_cofinite_specializations Ω (c n)) := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun n _ => (h1 n).1
  have prime_bound_of_valuation_reduction : U ⊓ LinearMap.ker ev = galois_double_theta_translate Ω (E N - hol_100 Ω p) := by
    rw [twm_100, e1, hp, logarithmic_bound_prod hC s fun n _ => (h1 n).1, Finset.sum_biUnion (hdis s),
      ← Finset.sum_congr rfl fun n _ => (h1 n).2.2, Finset.sum_add_distrib, Finset.sum_const, sc]
    congr 1; abel
  have hq : ∀ φ, φ ∈ galois_double_theta_translate Ω (E N - hol_100 Ω p) ↔ p⁻¹ * φ ∈ galois_double_theta_translate Ω (E N) := fun φ => by
    rw [← hmul p (E N) p0, mul_inv_cancel_left₀ p0]
  have em : (U ⊓ LinearMap.ker ev).map (eval_sum_eq_zero_map ∘ₗ LinearMap.mulLeft Ω p⁻¹) = (galois_double_theta_translate Ω (E N)).map eval_sum_eq_zero_map := by
    rw [Submodule.map_comp, prime_bound_of_valuation_reduction]
    congr 1
    ext ψ
    exact ⟨fun ⟨φ, h, e⟩ => e ▸ (hq φ).mp h, fun h => ⟨p * ψ, (hmul p _ p0 ψ).mpr h, inv_mul_cancel_left₀ p0 ψ⟩⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := valuation_injective_comparison hA ht (ν' := exists_rational_shift_diagonal fun P : (Finset.range k).biUnion Z => l N P)
    (eval_sum_eq_zero_map ∘ₗ LinearMap.mulLeft Ω p⁻¹) (bounded_subspace_mono hA ht hI.1 (inf_le_left (b := LinearMap.ker ev)))
    (bounded_subspace_mono hA ht (h_loc_16875 L Ω t ht _ _ fun P : (Finset.range k).biUnion Z => finite_sequence_average P.1).1 le_top) (fun b v hv' => ?_) fun v hv' h0 => ?_
  · rw [em] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection; linarith
  · have m := (hq v).mp (prime_bound_of_valuation_reduction ▸ hv')
    refine (weighted_radius_le_iff fun P : (Finset.range k).biUnion Z => finite_sequence_average P.1).mpr fun P => ?_
    obtain ⟨n', hn', hn⟩ := Finset.mem_biUnion.mp P.2
    have hpP : P.1.finrank_le_sum_local_contributions 0 p ∧ b.1 (P.1.val p) = 1 := by
      rw [hp]
      refine Finset.prod_induction _ (fun z => P.1.finrank_le_sum_local_contributions 0 z ∧ b.1 (P.1.val z) = 1) (fun a a' q q' =>
        ⟨by simpa using P.1.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 q.1 q'.1, by
          rw [P.1.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 q.1 q'.1, map_mul, q.2, q'.2, one_mul]⟩)
        ⟨Or.inr (P.1.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6).ge, ?_⟩ fun n hns => ?_
      · rw [← map_one (algebraMap Ω F), P.1.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, map_one]
      · have nn : n ≠ n' := by
          have := Finset.mem_range.mp hn'
          have := (Finset.mem_Ico.mp (hs ▸ hns)).1
          omega
        have q := wed_100 n n' nn P hn
        refine ⟨?_, ?_⟩
        · have := hC.to_add_valuation_1 Ω F P.1 0 _ _ (P.1.place_order_antitone zero_le_one q)
            (P.1.constant_regular_at_place hC.field_algebra_condition (algebraMap L Ω (c n' - c n)))
          rwa [sub_add_cancel] at this
        · rw [P.1.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 q]
          exact b.2.1 _ (sub_ne_zero.mpr fun e => nn (ci e).symm)
    have := valuation_bound_of_zero_free_polydisc n' P hn b v hv'.1
    rw [← mul_inv_cancel_left₀ p0 v, mul_assoc, P.1.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hpP.1
      (place_reduction_bound hC m P), map_mul, hpP.2, one_mul, mul_inv_cancel_left₀ p0] at this
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, v1 _ m]
  · have m : p⁻¹ * v ∈ galois_double_theta_translate Ω (E N) ⊓ LinearMap.ker eval_sum_eq_zero_map := ⟨(hq v).mp (prime_bound_of_valuation_reduction ▸ hv'), h0⟩
    rw [v2, hC.field_algebra_compatibility Ω F _ (by
      rw [le_mul_pow_succ_of_div_le, hcard, Finset.card_range]
      have : (E N).finrank_adjoin_le_card_of_galois_labels < k := by omega
      nlinarith)] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero p0)

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
