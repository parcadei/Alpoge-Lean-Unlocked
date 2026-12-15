import P.ExistsSubstHomPreservingConstant_M59043

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}
open scoped Classical
variable {s : ℂˣ} {g : T.G} {Φ : InvariantTensorStabilizer T} {q : ℕ}

theorem agree_on_field_of_agree_on_generators {S : Type} [CommRing S] [Algebra Alg_100 S] (a b : T.R →ₐ[Alg_100] S) (h : ∀ i, a (m.z i) = b (m.z i)) : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, a f = b f :=
  fun f s => Algebra.adjoin_le (S := AlgHom.equalizer a b) (Set.range_subset_iff.2 h) ((m.full f).1 s)
theorem fraction_field_evaluation (x : T.X) (b : Int_100 s g Φ) (l : m.Ari_100 A) (hy : ∀ γ ∈ m.Γ, (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) {k : ℕ}
    {a a' : Fin k → T.R} {μ : T.R} (hb : ∀ i, a' i ∈ T.exists_base_coordinates_of_galois_stable_line A) (e : ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (a' i) = if γ ∈ A then μ else 0)
    {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : ∃ t : Fin k → T.R, (∀ i, t i ∈ T.exists_base_coordinates_of_galois_stable_line (RationalBoxApproximation m (adjoint_conjugate_bracket_coordinates m Φ))) ∧ Φ μ * f = ∑ i, t i * Φ (a i) := by
  obtain ⟨ι, _, γ, h1, ⟨i₀, h2⟩, h3⟩ := paired_frame_bound_of_det (m := m) (H := RationalBoxApproximation m (adjoint_conjugate_bracket_coordinates m Φ)) (fun _ a => a.1) ((T.up A l.op).2.1 _ (subspace_image_mem_open l.op g))
  choose γ' r q using fun i => (analytic_polynomial_bound_condition_holds T m A l.op).1 T.R (T.ρ (g * γ i * g⁻¹) : T.R →+* T.R) (.id _) _ le_rfl
    (agree_on_field_of_agree_on_generators (T.ρ (g * γ i * g⁻¹) : T.R →ₐ[Alg_100] T.R) (.id _ _) fun j => Φ.injective ((realization_intertwines_conjugate_action b _ _).symm.trans ((h1 i).2 _ ⟨j, rfl⟩)))
  replace q : ∀ i, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ (g * γ i * g⁻¹) f = T.ρ (γ' i) f := q
  have key : ∀ i, ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = if γ' i ∈ A then Φ μ * f else 0 := fun i => by
    have : ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = T.ρ (γ i) f * Φ (∑ j, a j * T.ρ (γ' i) (a' j)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, realization_intertwines_conjugate_action b, q i _ (hb j), map_mul]; ring
    rw [this, e _ (r i)]
    split_ifs with c
    · rw [hf _ (hy _ (h1 i).1 fun y t => (q i y t).trans (t _ c)), mul_comm]
    · rw [map_zero, mul_zero]
  have n0 : ((Finset.univ.filter fun i => γ' i ∈ A).card : Alg_100) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, linear_combination_kernel_trivial x l.op l.le (r i₀) fun y t => (q i₀ y t).symm.trans (t _ h2.2)⟩⟩)
  refine ⟨fun j => ((Finset.univ.filter fun i => γ' i ∈ A).card : Alg_100)⁻¹ • ∑ i, T.ρ (γ i) (f * Φ (a' j)), fun j => (ThetaLevelHypotheses _).smul_mem
    (h3 _ ((ThetaLevelHypotheses _).mul_mem (mem_span_of_mem_bounded inf_le_left hf) (mem_span_of_mem_bounded inf_le_right (fixed_of_conjugate_fixed b (hb j))))).2.1 _, ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul Alg_100, inv_smul_smul₀ n0]
theorem compatible_ring_lift_const {σ : Type} {c : ℂ} (h : c ∈ V) : CompatibleRingLift V (C c : MvPowerSeries σ ℂ) := mem_iff_compatible_ring_lift.1 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem eval_monodromy (B : monodromy_comparison_condition m V q s g Φ x I τ) (f : T.R) : T.ev x (Φ f) = T.ev x f := by rw [B.pb.1, B.pb.2]
theorem transform_preserves_compatible_lift (G : PairedRepresentationBounds m V p) (B : monodromy_comparison_condition m V q s g Φ x I τ) {f : T.R} (h : CompatibleRingLift V (τ f)) : CompatibleRingLift V (τ (Φ f)) := by
  obtain ⟨d, k, n⟩ := exists_nonvanishing_derivation_evaluation B.exists_maximal_ideal_of_valuation.1
  have t := B.exists_maximal_ideal_of_valuation.1.2.2
  have a : ∀ f, constantCoeff (τ (Φ f)) = T.ev x f := fun f => (t.1 _).trans (eval_monodromy B f)
  exact mem_iff_compatible_ring_lift.1 ((fg_adjoin_and_is_transcendence_basis T m V p G d k x I τ n t _ (τ.comp (Φ : T.R →ₐ[Alg_100] T.R)) a f).symm.subst (motive := (· ∈ integral_power_series_subring V _))
    (subst_mem_map_range Subtype.val_injective (fun b => by simp [a]) (fun b => sub_mem (mem_iff_compatible_ring_lift.2 (B.fr _).1) (mem_iff_compatible_ring_lift.2 (compatible_ring_lift_const (B.exists_maximal_ideal_of_valuation.1.1.1 _))))
      (mem_iff_compatible_ring_lift.2 h)))
theorem bounded_relation_complexity_of_section_coordinate (pu : valuation_field_compatibility_1) (inj : ratio_data_of_finite_fiber_images) : differential_height_family_condition := by
  intro T m V p G s g Φ x I τ A B l hy
  obtain ⟨c, r⟩ := B.exists_maximal_ideal_of_valuation
  obtain ⟨φ, u, u', h1, h2, h3, h4, -, h5, abv_100, h7⟩ := local_sections_eq_near_of_eq G c r (eval_monodromy B) fun i => (B.fr i).1
  obtain ⟨d, k, un⟩ := c.1.2
  obtain ⟨N, n, dg, a, b, norm_bound_operator_action, e⟩ := exists_intermediate_degree_dvd T m A l d k
  obtain ⟨t1, t2, -⟩ := mixed_monomial_specialization c.2.2
  refine split_frame_of_ring_lift pu G c r l fun f hf => ?_
  choose t u1 mem_subfield_of_algebraic_sequence using fun o : Option (Fin n) => fraction_field_evaluation x B.pb.1 (arithmetic_function_family_of_intertwining l) hy (fun i => (norm_bound_operator_action i).2.1) e (f := o.elim f a)
    (by cases o; exacts [(m.sum_smul_div_pow_mem.1 hf).1, (norm_bound_operator_action _).1])
  obtain ⟨μ, v1, v2⟩ := exists_inverse_in_valuation_range (evaluation_mem_range G c r (transform_preserves_compatible_lift G B (compatible_lift_of_generators inj G c (pow_mem (m.mem_submonoid_of_conjugate_period_lattice V d) N))))
    (by rw [t1, eval_monodromy B, map_pow, map_pow, un, one_pow])
  choose j hj using fun i : Option (Fin n) × Fin n => G.2.elim fun _ ⟨_, _, _, g_of_lefschetz_and_symmetric_operators⟩ => g_of_lefschetz_and_symmetric_operators.den G.1 (t i.1 i.2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range j
  have key : ∀ F : MvPowerSeries (Fin T.n) ℂ, p ^ M * F ∈ (map (valuation_eval_hom_1 V)).range → ∀ J, coeff J F ∈ Alg_100 ∧ p ^ M * coeff J F ∈ V := fun F h J => by
    rw [← map_natCast C, ← map_pow] at h
    have tez_100 := (local_section_valuation_estimate.1 h).1 J
    have twm_100 := mul_mem (inv_mem (pow_mem (natCast_mem Alg_100 p) M)) ((local_section_valuation_estimate.1 h).2 J)
    rw [coeff_C_mul] at tez_100 twm_100
    exact ⟨by rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 G.1.ne_zero))] at twm_100, tez_100⟩
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := (m.sum_smul_div_pow_mem.1 hf).2
  refine power_series_of_small_linear_coeffs G.1 (valuation_prime_lt_one_1 G) (fun b => (h1 b).1) (fun b => ⟨(h1 b).2, fun J lift_residue_coordinates_2 => ?_⟩) (f := fun o : Option (Fin n) => height_estimate_of_quartic_duplication τ (o.elim f a))
    (A := fun o o' => o'.elim 0 fun i => μ * height_estimate_of_quartic_duplication τ (t o i) * u' ^ dg i) (fun _ => algebraic_coeff_of_algebraic_map G c r _) (fun o o' => key _ ?_) (fun o => ?_) none
    ((height_estimate_of_quartic_duplication τ).toRingHom.comp (m.A V ⊤).subtype) (fun y => evaluation_mem_range G c r (compatible_lift_of_generators inj G c y.2))
    ⟨P, scaled_corrections_mem_valuation_subring, (Polynomial.hom_eval₂ P _ (height_estimate_of_quartic_duplication τ).toRingHom f).symm.trans ((congrArg _ BinaryPolynomial_1).trans (map_zero _))⟩
  · have := weighted_bounds_mul (weighted_bounds_subst (constant_coeff_eq_zero_1 _) (fun b => (local_section_valuation_estimate.1 (mem_range_valuation_eval_map _ b)).1) ((B.fr (I b.succ)).2 (I 0))) (local_section_valuation_estimate.1 h2).1
    rw [← matrix_lift_unique (constant_coeff_eq_zero_1 _), map_sub, map_mul, map_mul, map_pow, map_pow, sub_mul, mul_right_comm, h7, mul_right_comm, abv_100, t2,
      ← map_pow C] at this
    replace this := this J
    rw [map_sub, coeff_mul_C, coeff_C_mul, map_add, coeff_C, if_neg (by rintro rfl; simp at lift_residue_coordinates_2), zero_add] at this
    have w := V.valuation.map_add_lt this (show V.valuation (T.ev x (m.z (I 0)) * coeff J (height_estimate_of_quartic_duplication τ (m.z (I b.succ)) ^ p)) < 1 by
      rw [map_mul, (evaluation_valuation_eq_one G c).2, one_mul]; exact valuation_linear_coeff_prime_pow_lt_one G.1 (valuation_prime_lt_one_1 G) (local_section_valuation_estimate.1 (evaluation_mem_range G c r (compatible_lift_of_generators inj G c (m.coordinate_mem_of_irreducible_chart V _)))).1 lift_residue_coordinates_2)
    rwa [sub_add_cancel, map_mul, map_pow, (evaluation_valuation_eq_one G c).2, one_pow, mul_one] at w
  · cases o' with
    | none => exact mul_mem (pow_mem (natCast_mem _ p) M) (zero_mem _)
    | some i =>
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hM ⟨(o, i), rfl⟩)
      have := evaluation_mem_range G c r (compatible_lift_of_integral inj G c r (Set.finite_range _) (Set.forall_mem_range.2 fun i => (B.fr i).1)
        ((ThetaLevelHypotheses _).mul_mem (pow_mem (natCast_mem _ p) _) (u1 o i)) (hj (o, i)))
      rw [map_mul, map_pow, map_natCast] at this
      convert mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) D) v1) this) (pow_mem h3 (dg i)) using 1
      simp only [Option.elim]; ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add]
    rw [← one_mul (height_estimate_of_quartic_duplication τ _), ← v2, mul_comm _ μ, mul_assoc, ← map_mul, mem_subfield_of_algebraic_sequence, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h5 _ _ (norm_bound_operator_action i).2.2, map_mul, ← mul_one (μ * _), ← one_pow (dg i), ← h4]; ring
theorem exists_polynomial_of_unit_derivative {S : Type} [CommRing S] [Algebra Alg_100 S] (a : T.R →ₐ[Alg_100] S) (u : S) :
    ∃ σ : T.R →ₐ[Alg_100] S, ∀ j f, T.ideal_tuple_condition j f → σ f = a f * u ^ j :=
  ⟨(Polynomial.eval₂AlgHom a u fun _ => Commute.all _ _).comp T.recursive_weight_bound, fun _ _ d =>
    (congrArg (Polynomial.eval₂ _ u) (weight_eq_monomial d)).trans (Polynomial.eval₂_monomial _ _)⟩
theorem mem_of_valuation_sub_lt_one_1 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem ((O.valuation_le_one_iff _).1 h.le) k
theorem valuation_one_of_close {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : O.valuation b = 1) :
    O.valuation a = 1 := (Valuation.map_eq_of_sub_lt _ (h.trans_eq k.symm)).trans k
theorem specialization_mem_iff {σ Ψ} (q0 : q ≠ 0) (F : section_coordinate_condition V q σ) (S : induced_specialization m σ Ψ A x) (f : T.R) : Ψ f ∈ m.B V A ↔ f ∈ m.B V A := by
  have i : ∀ Θ : T.R →+* T.R, m.A V ⊤ ≤ (m.A V ⊤).comap Θ → ∀ f, IsIntegral (m.A V ⊤) f → IsIntegral (m.A V ⊤) (Θ f) :=
    fun Θ h f => m.integral_elem_map Θ fun a r => isIntegral_algebraMap (x := (⟨_, h r⟩ : m.A V ⊤))
  rw [m.sum_smul_div_pow_mem, m.sum_smul_div_pow_mem, S.2.2.1]
  refine and_congr_right fun _ => ⟨fun h => Ψ.symm_apply_apply f ▸ i Ψ.symm.toRingHom (m.generated_subring_le (fun c r => ?_) fun j => ?_) _ h,
    i Ψ.toRingHom (m.generated_subring_le (fun c r => ?_) fun j => ?_) f⟩
  · have al := (mem_algebraicClosure_iff.1 c.2).algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
    obtain ⟨b, e, e'⟩ := exists_algebraic_conjugate_lift S.1.1 ⟨σ.symm c, mem_algebraicClosure_iff.2 al⟩
    obtain rfl : b = c := Subtype.ext (e.trans (σ.apply_symm_apply _))
    refine (Ψ.symm_apply_eq.2 e'.symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.derivation_variable_mem_supported (by_contra fun n => ?_))
    have l : V.valuation (σ.symm b)⁻¹ < 1 := (norm_lt_one_iff_mem_of_fraction V).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (F _ ((V.valuation_le_one_iff _).1 l.le) al.inv) (show V.valuation ((σ.symm b)⁻¹ ^ q) < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le l q0)
    rw [sub_add_cancel, map_inv₀ σ, σ.apply_symm_apply, norm_lt_one_iff_mem_of_fraction, inv_inv, inv_eq_zero] at this
    exact this.elim (fun z => n (by simp [z])) fun z => z r
  · exact (Ψ.symm_apply_eq.2 (S.2.1 j).symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.coordinate_mem_of_irreducible_chart V j)
  · obtain ⟨b, e, e'⟩ := exists_algebraic_conjugate_lift S.1.1 c
    exact e'.symm.subst (motive := (· ∈ m.A V ⊤)) (m.derivation_variable_mem_supported (e ▸ mem_of_valuation_sub_lt_one_1 (F _ r (mem_algebraicClosure_iff.1 c.2)) (pow_mem r q)))
  · exact (S.2.1 j).symm.subst (motive := (· ∈ m.A V ⊤)) (m.coordinate_mem_of_irreducible_chart V j)
theorem weighted_bound_const {σ : Type} {c : ℂ} (h : V.valuation c < 1) : WeightedIrreducibilityBounds V (C c : MvPowerSeries σ ℂ) := fun a => by
  rw [coeff_C]; split_ifs; exacts [h, by simp]
theorem valuation_minor_bound (inj : ratio_data_of_finite_fiber_images) : ring_lift_and_power_comparison_condition := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l exists_unique_adic_variable_lift
  have exists_subst_hom_preserving_constant := specialization_mem_iff (pow_ne_zero e G.1.ne_zero) F S
  obtain ⟨c, r⟩ := B.exists_maximal_ideal_of_valuation
  obtain ⟨e1, e2⟩ := ideal_condition_of_analytic_extension inj T m V p G A l.1 l.2.1 exists_unique_adic_variable_lift
  have ist_101 : ∀ f ∈ m.B V A, CompatibleRingLift V (τ (Φ (Ψ f))) := fun f h => transform_preserves_compatible_lift G B (e1 x I τ c _ ((exists_subst_hom_preserving_constant f).2 h))
  have polynomial_index_of_pair := fun i => mem_iff_compatible_ring_lift.2 (compatible_lift_of_generators inj G c (m.coordinate_mem_of_irreducible_chart V i))
  have map_zeta_ratio_inv_action := (evaluation_valuation_eq_one G c).2
  have z0 : T.ev x (m.z (I 0)) ^ p ^ e ≠ 0 := pow_ne_zero _ fun z => by simp [z] at map_zeta_ratio_inv_action
  have mv : ∀ f ∈ m.B V A, V.valuation (T.ev x (Ψ f) - T.ev x f ^ p ^ e) < 1 := fun f h => by
    rw [S.2.2.2 f (m.sum_smul_div_pow_mem.1 h).1]; exact F _ (eval_mem_of_generators_mem c.1.1 h) (is_algebraic_eval_of_cartier_image r f)
  obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u ∈ integral_power_series_subring V _, constantCoeff u = 1 ∧ ∀ i, WeightedIrreducibilityBounds V (τ (Φ (m.z i)) * u - τ (m.z i) ^ p ^ e) := by
    obtain ⟨h, a1, a2⟩ := exists_inverse_in_valuation_range (local_section_valuation_estimate.2 ⟨(B.fr (I 0)).1, coeff_mem_algebraic_numbers G c r _⟩) (by rw [c.2.2.1, eval_monodromy B, map_zeta_ratio_inv_action])
    have k : V.valuation (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e - 1) < 1 := by
      have := mv _ (m.top_bound_le_subgroup_bound l.2.1 (m.coordinate_mem_of_irreducible_chart V (I 0)))
      rwa [div_sub_one z0, map_div₀, map_pow, map_zeta_ratio_inv_action, one_pow, div_one, ← congrArg (T.ev x · - _) (S.2.1 _)]
    have k' := compatible_ring_lift_const (σ := Fin (T.n + 1)) (mem_of_valuation_sub_lt_one_1 k (one_mem V))
    refine ⟨_, mul_mem (mul_mem (pow_mem (polynomial_index_of_pair (I 0)) (p ^ e)) (mem_iff_compatible_ring_lift.2 k')) (mem_iff_compatible_ring_lift.2 (local_section_valuation_estimate.1 a1).1), by
      rw [map_mul, map_mul, map_pow, c.2.2.1, constantCoeff_C, mul_div_cancel₀ _ z0, ← eval_monodromy B, ← c.2.2.1, ← map_mul, a2, map_one],
      fun i a => ?_⟩
    have := V.valuation.map_add_lt (weighted_bounds_mul (weighted_bounds_mul ((B.fr i).2 (I 0)) (local_section_valuation_estimate.1 a1).1) k' a)
      (weighted_bounds_mul (weighted_bound_const k) (mem_iff_compatible_ring_lift.1 (pow_mem (polynomial_index_of_pair i) (p ^ e))) a)
    rw [← map_add] at this
    convert this using 3
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination τ (m.z i) ^ p ^ e * C (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e) * a2
  obtain ⟨θ, t1⟩ := exists_polynomial_of_unit_derivative (τ.comp (Φ : T.R →ₐ[Alg_100] T.R)) u
  replace t1 : ∀ j f, T.ideal_tuple_condition j f → θ f = τ (Φ f) * u ^ j := t1
  have m1 : ∀ f : m.B V A, θ (Ψ f) ∈ integral_power_series_subring V _ := fun f => by
    rw [recursive_weight_coeff_sum f.1, map_sum, map_sum]
    exact sum_mem fun j _ => t1 j _ (S.1.2.1 j _ (recursive_coeff_mem_1 _ j)) ▸ mul_mem (mem_iff_compatible_ring_lift.2 (ist_101 _ (coeff_recursive_weight_mem f.2 j))) (pow_mem u0 j)
  have dot_product_singleton_words : ∀ f : m.B V A, τ f ∈ integral_power_series_subring V _ := fun f => mem_iff_compatible_ring_lift.2 (e1 x I τ c _ f.2)
  have t2 : ∀ f, constantCoeff (θ f) = T.ev x f := fun f => by
    rw [recursive_weight_coeff_sum f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [t1 j _ (recursive_coeff_mem_1 f j), map_mul, map_pow, u1, one_pow, mul_one, c.2.2.1, eval_monodromy B]
  haveI := residue_char_of_valuation_lt_one G.1 (valuation_prime_lt_one_1 G)
  haveI := Fact.mk G.1
  haveI := charP_of_injective_ringHom (C_injective (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V)) p
  haveI := NoZeroDivisors.to_isDomain (ZeroFreePolydisc T (IsLocalRing.ResidueField V))
  let a₁ := (dist_le_of_rare_residue_error V _).comp (((θ).toRingHom.comp (Ψ.toRingHom.comp (m.B V A).subtype)).codRestrict _ m1)
  let τ' := ((τ).toRingHom.comp (m.B V A).subtype).codRestrict _ dot_product_singleton_words
  let a₂ := (iterateFrobenius _ p e).comp ((dist_le_of_rare_residue_error V _).comp τ')
  have transfer_definable_iff_from_distinguished_model : ∀ f, a₁ f - a₂ f = dist_le_of_rare_residue_error V _ ((⟨_, m1 f⟩ : integral_power_series_subring V _) - (⟨_, dot_product_singleton_words f⟩ : integral_power_series_subring V _) ^ p ^ e) := fun f => by rw [map_sub, map_pow]; rfl
  have eqv : ∀ f, a₂ f = a₁ f ↔ WeightedIrreducibilityBounds V (θ (Ψ f) - τ f ^ p ^ e) := fun f => by rw [eq_comm, ← sub_eq_zero, transfer_definable_iff_from_distinguished_model, reduced_pullback_finite_type]; rfl
  have := e2 _ (RingHom.ker (constantCoeff (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V))) a₂ a₁ (RingHom.ker_ne_top _) (fun f h => by
      obtain ⟨y, k, q⟩ := m.generated_subring_le (S := (a₂.eqLocus a₁).map (m.B V A).subtype) (fun a t => ⟨⟨_, m.top_bound_le_subgroup_bound l.2.1 (m.derivation_variable_mem_supported t)⟩, (eqv _).2 (by
        obtain ⟨b, e, e'⟩ := exists_algebraic_conjugate_lift S.1.1 a
        change WeightedIrreducibilityBounds V (θ (Ψ (algebraMap Alg_100 _ a)) - τ (algebraMap Alg_100 _ a) ^ _)
        rw [e', AlgHom.commutes, AlgHom.commutes, definable_forall, definable_forall, ← map_pow, ← map_sub, e]
        exact weighted_bound_const (F _ t (mem_algebraicClosure_iff.1 a.2))), rfl⟩) (fun i => ⟨⟨_, m.top_bound_le_subgroup_bound l.2.1 (m.coordinate_mem_of_irreducible_chart V i)⟩, (eqv _).2 (by
        change WeightedIrreducibilityBounds V (θ (Ψ (m.z i)) - _)
        rw [S.2.1, t1 1 _ (m.map_zeta_ratio_inv_action i), pow_one]; exact mem_subfield_of_algebraic_sequence i), rfl⟩) h
      exact (Subtype.ext q : y = f) ▸ k)
    (c.1.2.imp fun d k => ⟨k.1, fun f q => by
      obtain ⟨h, a1, a2⟩ := exists_inverse_in_valuation_range (local_section_valuation_estimate.2 ⟨mem_iff_compatible_ring_lift.1 (dot_product_singleton_words f), coeff_mem_algebraic_numbers G c r _⟩) (by rw [c.2.2.1, q, k.2])
      exact ((IsUnit.of_mul_eq_one (a := τ' f) ⟨h, mem_iff_compatible_ring_lift.2 (local_section_valuation_estimate.1 a1).1⟩ (Subtype.ext a2)).map (dist_le_of_rare_residue_error V _)).map (iterateFrobenius _ p e)⟩) fun f => by
      rw [← neg_mem_iff, neg_sub, transfer_definable_iff_from_distinguished_model, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, coeff_reduction_eq_residue, submodule_bound_of_compatible_valuations]
      change V.valuation (constantCoeff (θ (Ψ f) - τ f ^ p ^ e)) < 1
      rw [map_sub, map_pow, t2, c.2.2.1]; exact mv _ f.2
  refine ⟨exists_subst_hom_preserving_constant, fun j f h d => ⟨ist_101 f h, fun i => ?_⟩⟩
  have w := (eqv ⟨f, h⟩).1 (RingHom.congr_fun this _)
  rw [t1 j _ (S.1.2.1 j f d)] at w
  have tez_100 := (reduced_pullback_finite_type (.mk _ (mem_iff_compatible_ring_lift.2 (ist_101 f h)) * Subtype.mk u u0 ^ j - Subtype.mk _ (dot_product_singleton_words ⟨f, h⟩) ^ p ^ e)).2 w
  have twm_100 := (reduced_pullback_finite_type (.mk _ (mem_iff_compatible_ring_lift.2 (B.fr i).1) * Subtype.mk u u0 - Subtype.mk _ (polynomial_index_of_pair i) ^ p ^ e)).2 (mem_subfield_of_algebraic_sequence i)
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (reduced_pullback_finite_type (Subtype.mk _ (polynomial_index_of_pair i) ^ (p ^ e * j) * Subtype.mk _ (mem_iff_compatible_ring_lift.2 (ist_101 f h)) -
    Subtype.mk _ (mem_iff_compatible_ring_lift.2 (B.fr i).1) ^ j * Subtype.mk _ (dot_product_singleton_words ⟨f, h⟩) ^ p ^ e)).1 ?_
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at tez_100 twm_100 ⊢
  rw [pow_mul, ← twm_100, ← tez_100]; ring

end finite_scale_index.ValuationLinearAlgebra.P
