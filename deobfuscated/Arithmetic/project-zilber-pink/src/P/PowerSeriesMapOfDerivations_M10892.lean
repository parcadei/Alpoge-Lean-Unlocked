import P.CompatibleLevelOperators_M91914
import P.HomogeneousMemSpanOfDegreeGt_M12302
import P.AbsoluteValueValuationConditionHolds_M36025

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.polynomial_ideal_degree_condition
open SiegelGeometry.scalar_extension_condition_1 finite_scale_index.N
variable {σ K L : Type} [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Fintype σ] {n : ℕ} {T : σ → L}
  {W : ValuationSubring ℂ} {q : mem_valuation_subring_of_over T →+* ℂ} {V : ValuationSubring L}

theorem power_series_map_of_derivations (hT : IsTranscendenceBasis ℚ T) (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1))
    {α β : L} (ha : α ∈ mem_valuation_subring_of_over T) (hb : β ∈ mem_valuation_subring_of_over T) (exi_122 : W.valuation (val q β) ≠ 0)
    (h : ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → O.valuation α ≤ O.valuation β) : W.valuation (val q α) ≤ W.valuation (val q β) ∧
      (W.valuation (val q α) = W.valuation (val q β) → ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → O.valuation α = O.valuation β) := by
  have := hT.isAlgebraic_field
  have h_ne_zero_720 : β ≠ 0 := fun e => exi_122 (by rw [e, place_val_zero, map_zero])
  obtain ⟨w, ist_101, tez_100, ite_101⟩ := jacobian_minor_criterion_1 (fraction_field_image_of_independent hT.1) (aeval_mem_of_integral_coeffs V fun i => (hq ⟨_, generator_mem_1 T i⟩).2.1) (f := α / β) fun O t =>
    O.mem_of_valuation_le_one _ (map_div₀ O.valuation α β ▸ div_le_one_of_le₀ (h O t) zero_le)
  have a1 := mem_iff_is_integral.2 ist_101
  have a2 := mem_iff_is_integral.2 ite_101
  have e : w * α = w * (α / β) * β := by field_simp
  have e' := congrArg (fun b => W.valuation (val q b)) e
  simp only [residue_congr_mul q a1 ha, residue_congr_mul q a2 hb, map_mul] at e'
  rw [val_of_cross_mul q a1, (valuation_aeval_le_pow (hq _).1).eq_or_lt.resolve_right fun l => ((hq ⟨w, a1⟩).2.2.2 l).ne tez_100, one_mul, val_of_cross_mul q a2] at e'
  refine ⟨e'.trans_le (mul_le_of_le_one_left' (valuation_aeval_le_pow (hq _).1)), fun p O t => ?_⟩
  have := congrArg O.valuation e
  rwa [map_mul, map_mul, (valuation_aeval_le_pow (EvenAutomorphicFunctionConditions.mem_of_automorphic_norm_identity t a1)).eq_or_lt.resolve_right fun l => (t.2 _ ist_101 l).ne tez_100,
    (valuation_aeval_le_pow (EvenAutomorphicFunctionConditions.mem_of_automorphic_norm_identity t a2)).eq_or_lt.resolve_right fun l => ((hq ⟨_, a2⟩).2.2.1 (t.2 _ ite_101 l)).ne
      (mul_right_cancel₀ exi_122 (by rw [← e', p, one_mul])), one_mul, one_mul] at this

theorem complex_of_rooted_direction_system (valuation_small_coordinate_estimate : valuation_extension_condition_16) (fac : field_valuation_comparison) {j : K →+* L} {Ψ : Finset K} {N e A E : ℕ} {a : K → ℕ} {t : Fin n → K} {i₀ : σ} {f : Fin n → σ}
    (hT : IsTranscendenceBasis ℚ T) (e0 : 0 < e) (inverse_matrix_relations : 0 < E) (hΨ : ∀ ψ ∈ Ψ, N * ψ ∈ mem_valuation_subring_of_over t)
    (he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ)
    (hf : ∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i))
    (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) (q0 : val q (T i₀) ≠ 0)
    (bracket_quadratic_form_le : W.valuation (val q (T i₀)) < 1) (hN : W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1)
    (ha : ∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) :
    BoundedCoefficientFamily j {O | EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O} (T i₀ ^ (e * E)) A N a t Ψ := by
  have := hT.isAlgebraic_field
  have : Nonempty σ := ⟨i₀⟩
  have tendsto_padic_of_pow_dvd_sub := generator_mem_1 T i₀
  have p0 : 0 < W.valuation (val q (T i₀)) := zero_lt_iff.2 (W.valuation.ne_zero_iff.2 q0)
  have pl := fun a b : ℕ => pow_le_pow_iff_right_of_lt_one₀ (m := a) (n := b) p0 bracket_quadratic_form_le
  have az : ∀ ψ ∈ Ψ, N * j ψ ∈ mem_valuation_subring_of_over T := fun ψ m => mem_valuation_intersection_iff.2 fun O o => by
    have := mem_valuation_intersection_iff.1 (hΨ ψ m) (O.comap j) fun i => show j _ ∈ O from (hf i).2 ▸ mul_mem (pow_mem (o _) _) (o _)
    rwa [ValuationSubring.mem_comap, map_mul, map_natCast] at this
  rw [Nat.cast_mul, map_mul] at hN
  have valuation_nat_cast_eq_one_of_ne_zero : ∀ m : ℕ, W.valuation m = 1 → V.valuation m = 1 := fun m h => (valuation_nat_le_one _ m).eq_or_lt.resolve_right fun l =>
    ((hq m).2.2.1 l).ne (by rwa [map_natCast])
  have n1 : ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → O.valuation N = 1 := fun O t => (valuation_nat_le_one _ N).eq_or_lt.resolve_right fun l =>
    (t.2 _ (mem_iff_is_integral.1 (natCast_mem _ N)) l).ne (valuation_nat_cast_eq_one_of_ne_zero N (left_eq_one_of_mul_eq_one_1 (valuation_nat_le_one _ _) (valuation_nat_le_one _ _) hN))
  have power_growth_estimate_of_le_pow : ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → ∀ b, O.valuation (N * b) = O.valuation b := fun O t b => by rw [map_mul, n1 O t, one_mul]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (O : ValuationSubring L) c, O.valuation (T i₀ ^ (e * E)) ^ c = O.valuation (T i₀ ^ (e * E * c)) := fun O c => by
    rw [pow_mul _ (e * E), map_pow _ _ c]
  have qp : ∀ c, W.valuation (val q (T i₀ ^ c)) = W.valuation (val q (T i₀)) ^ c := fun c => by rw [valuation_bound_of_curve_expansion q tendsto_padic_of_pow_dvd_sub, map_pow]
  have u1 : ∀ ψ ∈ Ψ, (∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → O.valuation (j ψ) ≤ O.valuation (T i₀ ^ (e * E * a ψ))) →
      Mat_100 j {O | EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m h O t => by
    rw [exists_uniform_valuation_bound_of_is_algebraic, ← power_growth_estimate_of_le_pow O t]
    exact (power_series_map_of_derivations hT hq (az ψ m) (pow_mem tendsto_padic_of_pow_dvd_sub _) (qp _ ▸ pow_ne_zero _ p0.ne') fun O t => (power_growth_estimate_of_le_pow O t _).trans_le (h O t)).2
      ((ha ψ m).2.trans (qp _).symm) O t
  have mem_subfield_of_algebraic_sequence : ∀ ψ ∈ Ψ, ∀ c, (∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O → O.valuation (j ψ) = O.valuation (T i₀ ^ c)) →
      Mat_100 j {O | EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m c h => u1 ψ m fun O t => by
    have := (power_series_map_of_derivations hT hq (pow_mem tendsto_padic_of_pow_dvd_sub c) (az ψ m) ((ha ψ m).2 ▸ pow_ne_zero _ p0.ne') fun O t => ((power_growth_estimate_of_le_pow O t _).trans (h O t)).ge).1
    rw [qp, (ha ψ m).2, pl] at this
    rw [h O t, map_pow, map_pow]
    exact pow_le_pow_of_le_one zero_le (valuation_aeval_le_pow (EvenAutomorphicFunctionConditions.mem_of_automorphic_norm_identity t tendsto_padic_of_pow_dvd_sub)) this
  refine ⟨fun O t => valuation_aeval_le_pow (EvenAutomorphicFunctionConditions.mem_of_automorphic_norm_identity t (pow_mem tendsto_padic_of_pow_dvd_sub _)), fun O t => O.mem_of_valuation_le_one _ (by rw [map_inv₀, n1 O t, inv_one]),
    fun O t i => ?_, fun ψ m => (ha ψ m).1, fun ψ m h => u1 ψ m fun O t => exists_uniform_valuation_bound_of_is_algebraic O _ ▸ h O t,
    fun ψ m c h => mem_subfield_of_algebraic_sequence ψ m _ fun O t => (h O t).trans (exists_uniform_valuation_bound_of_is_algebraic O c), fun ψ m ψ' m' d l => ?_, fun ψ m u h => ?_⟩
  · rw [exists_uniform_valuation_bound_of_is_algebraic, (hf i).2, map_mul]
    exact mul_le_of_le_one_right' (valuation_aeval_le_pow (EvenAutomorphicFunctionConditions.mem_of_automorphic_norm_identity t (generator_mem_1 T _)))
  · have := W.valuation.map_sub_le (ha ψ m).2.le ((ha ψ' m').2.trans_le ((pl _ _).2 (Nat.mul_le_mul_left _ l)))
    rw [← val_sub_1 q (az ψ m) (az ψ' m'), ← mul_sub, ← map_sub, (ha _ d).2, pl] at this
    exact Nat.le_of_mul_le_mul_left this (mul_pos e0 inverse_matrix_relations)
  refine (fac σ L T hT i₀ V (j ψ) (e * E * A) (fun i => (hq ⟨_, generator_mem_1 T i⟩).2.1)
    (fun z => pow_ne_zero _ p0.ne' (by rw [← (ha ψ m).2, z, mul_zero, place_val_zero, map_zero]))
    (valuation_nat_cast_eq_one_of_ne_zero _ (left_eq_one_of_mul_eq_one_1 (valuation_nat_le_one _ _) (valuation_nat_le_one _ _) ((mul_comm _ _).trans hN))) (fun O t => ⟨mem_atlas_of_linear_generators (n1 O t) (EvenAutomorphicFunctionConditions.mem_of_automorphic_norm_identity t (az ψ m)),
      fun g hg => ?_⟩) fun O t => O.mem_of_valuation_le_one _ (map_div₀ O.valuation _ _ ▸ div_le_one_of_le₀ (exists_uniform_valuation_bound_of_is_algebraic O A ▸ h O t) zero_le)).elim
    fun c h => mem_subfield_of_algebraic_sequence ψ m c fun O t => (h.2 O t).trans (map_pow _ _ _).symm
  obtain z | l := (valuation_aeval_le_pow (EvenAutomorphicFunctionConditions.mem_of_automorphic_norm_identity t tendsto_padic_of_pow_dvd_sub)).eq_or_lt
  · obtain ⟨π, hπ, o⟩ := t.1
    exact u O t (by rw [map_pow, z, one_pow]) g.toRingEquiv (automorphism_mem_ring_stabilizer (fraction_field_image_of_independent hT.1) hπ o hg) fun i => show g _ = _ by
      rw [(hf i).2, map_mul, map_pow, alg_equiv_fix_generator, alg_equiv_fix_generator]
  · obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := valuation_small_coordinate_estimate σ L T hT i₀ e O {j ψ} g.toRingEquiv e0 (EvenAutomorphicFunctionConditions.over t l) (alg_equiv_fix_generator g) fun b hb => hg b (mem_iff_is_integral.1 hb)
    exact (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (Finset.mem_singleton_self _)).trans (he κ (fun i => by
      rw [(hf i).2, mul_assoc, pow_mul, map_mul, map_pow, shifted_commutator_sandwich_eq_zero, mul_106 _ (hf i).1]) ψ m)

theorem finite_valuation_criterion_2 : number_field_valuation_hypothesis_13 := by
  intro valuation_small_coordinate_estimate fac sh n K _ _ _ x Φ hx hΦ
  classical
  obtain ⟨Ψ, B, N, sub, is_compatible_lie_extension, hΨ, hB, H⟩ := local_congruence_of_intertwining sh n x Φ hx hΦ
  obtain ⟨M, M0, hM⟩ := eventually_norm_sub_fderiv_le_second_variable ((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ (Ψ ∪ B)) Prod.fst Prod.snd
  choose! s _ hs using fun (t : Fin n → K) b (h : b ∈ mem_valuation_subring_of_over t) => conj h
  have finite_pair_index_1 := mul_pos is_compatible_lie_extension M0
  refine ⟨Ψ, _, (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial, sub, finite_pair_index_1,
    Nat.factorial_pos _, hΨ, fun a => (H a).imp fun t exists_ring_maps_with_nilpotent_images => ?_⟩
  have matrix_relation_of_mem : ∀ b ∈ mem_valuation_subring_of_over x, b ∈ divisor_section_space_1 t := fun b h => mem_iff_forall_valuation_subrings.2 fun O o r => mem_valuation_intersection_iff.1 h O (exists_ring_maps_with_nilpotent_images.int O o (by simpa using r (N : ℚ)⁻¹))
  have mt := Fintype.mem_piFinset.2 exists_ring_maps_with_nilpotent_images.mem
  have az : ∀ b ∈ Ψ ∪ B, (N * M : ℕ) * b ∈ mem_valuation_subring_of_over t := fun b h => by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ N) (hM (t, b) (Finset.mem_product.2 ⟨mt, h⟩)
      (matrix_relation_of_mem b ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b))))
  have h_loc_1964 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨algebraic_independent_of_section_generators hx fun i => matrix_relation_of_mem _ (generator_mem_1 x i), exists_ring_maps_with_nilpotent_images.mem, h_loc_1964, fun L _ _ _ j => ?_⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup
      fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    have := eve_101 ((s t ((N * M : ℕ) * ψ)).image j) (fun i => Finset.mem_image.2 (hs t _ (h_loc_1964 ψ m) L j (ι ^ i) fun k => fixed_of_pow_fixed_near_one (h k) i))
      (Finset.card_image_le.trans (Finset.le_sup (f := fun p : (Fin n → K) × K => (s p.1 ((N * M : ℕ) * p.2)).card)
        (b := (t, ψ)) (Finset.mem_product.2 ⟨mt, m⟩)))
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 finite_pair_index_1.ne') this
  refine ⟨fun ι h => ⟨he ι h, (exists_ring_maps_with_nilpotent_images.weighted_monomial_mem L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E hT inverse_matrix_relations hf hq q0 bracket_quadratic_form_le hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact exists_ring_maps_with_nilpotent_images.ord L j _ _ A ((complex_of_rooted_direction_system valuation_small_coordinate_estimate fac hT (Nat.factorial_pos _) inverse_matrix_relations h_loc_1964 he hf hq q0 bracket_quadratic_form_le hN ha).mono finite_pair_index_1 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

theorem bivariate_monomial_eq : finite_enlargement_for_weighted_tuples := finite_valuation_criterion_2 valuation_small_coordinate_estimate exists_uniformizer_pow_mul_unit_1 box_parametrization_principle.finite_polynomial_system_estimate

end finite_scale_index.H.polynomial_ideal_degree_condition
