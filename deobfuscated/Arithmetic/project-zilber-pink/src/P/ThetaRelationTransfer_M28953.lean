import P.ScaledFiltrationIndependent_M16787
import P.ExistsBoundedIndexSpanningFamily_M80325

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property.X
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra finite_scale_index.L finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv Gal_100 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)

theorem theta_relation_transfer_1 {F : ℕ → ℕ} {𝒮 : DerivationEmbeddingInvariance} (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators F) (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (lie_normalizer_bound : scale_valuation_extension_condition) (norm_lt_one_of_trace_bounds : conjugate_period_lattice_of_rank_one_tests) (curve_point_vanishing_of_fiber_hypotheses : intermediate_field_lifting_condition_1) (recursive_bound_iff_norm_le : PolynomialMethods.M.scale_valuation_extension_condition F) (nb : PolynomialMethods.M.mul_pair_matrix_eq_mul_single F)
    (tor : PolynomialMethods.M.rational_box_arithmetic_condition F) : PolynomialMethods.M.prime_power_residue_ring (PolynomialMethods.mem_succ_of_bounded_iteration F) 𝒮 := fun D 𝔱 ρ C M T o m R derivation_residue_set adjoint_conjugate_bracket_coordinates => by
  classical
  have one := derivation_residue_set.1
  have is := adjoint_conjugate_bracket_coordinates.is
  obtain ⟨sd, -, mul_mem_both, -⟩ := adjoint_conjugate_bracket_coordinates.sz
  obtain ⟨M0, lie_word_functional_list, conjugate_orbit_condition⟩ := id mul_mem_both
  have inu_100 := one.2.1
  obtain ⟨E, E', t, i, h_loc_19501, h_loc_2057, odd_box_size_mul_square, dg⟩ := exists_algebraic_projector_frame ρ
  have h_loc_4884 := dg _ _ ρ.exists_common_valuation_denominator.2.2
  have dq : ∀ {S : Subring ℂ} {X : transform_compatible D.n ℂ} {l : _ → ℂ}, LabelledRowArray S E → LabelledRowArray S E' → (∀ j, X *ᵥ ρ.e j = l j • ρ.e j) → LabelledRowArray S X → ∀ j, l j ∈ S :=
    fun a a' e h j => t.apply_symm_apply j ▸ (row_array_diagonal_iff i a a').1 (dg _ _ e ▸ h) (t.symm j)
  have := transfer_invariant_valuation_predicate.exi_103 sd.1
  have n0 : D.n ≤ R := sd.2.1.1
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le n0
  have affine_product_remainder_le : ∀ x y, PolynomialMethods.is_dependent_over_set R (E x y) := fun x y => odd_box_size_mul_square x y ▸ derivation_residue_set.2.2.1 _ (x, ())
  have h_loc_10849 := transfer_invariant_valuation_predicate.inst_matrix_inverse_regularity affine_product_remainder_le i nn
  have uniform_bound_self_adjoint_integral_matrix : ∀ σ, PolynomialMethods.is_dependent_over_set (F (F (F R))) (ρ.a σ) := fun σ => by
    have := transfer_invariant_valuation_predicate.valuation_matrix_mul (transfer_invariant_valuation_predicate.valuation_matrix_mul h_loc_10849 (E' := intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le ρ.ω)) (fun x y => (PolynomialMethods.M.exists_bounded_annihilator_rat (derivation_residue_set.2.2.2 x y)).up) (by omega)) (fun x y => (affine_product_remainder_le x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [integral_matrix_cast_eq, h_loc_4884, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  have mv : ∀ {p} {v : PadicComplexValuation p} {b z}, p.Prime → PolynomialMethods.is_dependent_over_set b z → b < p → z ∈ v.V := fun hp h o => PolynomialMethods.M.algebraic_eventually_mem_valuation_ring h _ hp o _ (PadicComplexValuation.lt _)
  have fr : ∀ p (v : PadicComplexValuation p), p.Prime → PolynomialMethods.mem_succ_of_bounded_iteration F R < p → (M < p ∧ LabelledRowArray v.V.toSubring E ∧ LabelledRowArray v.V.toSubring E') ∧ (scaled_mul_mem_filtration D.L ℂ).det⁻¹ ∈ v.V ∧
      ∀ σ δ, Gal_100 v 𝔱 M (ρ.e (σ, 1)) δ → δ ∈ ρ.H v.V p M σ := fun p v hp l => ⟨⟨by omega, fun x y => mv hp (affine_product_remainder_le x y) (by omega),
    fun x y => mv hp (h_loc_10849 x y) (by omega)⟩, mv hp (PolynomialMethods.AckermannBounds_1.dependent_inv (transfer_invariant_valuation_predicate.analytic_at_det_of_entries (PolynomialMethods.M.scaled_filtration_independent transfer_invariant_valuation_predicate sd) (by omega))) (by omega), fun σ δ h => by
      simpa using (nb D 𝔱 ρ M R sd derivation_residue_set mul_mem_both p hp (by omega) _ v.lt σ).2 v.lt 1 1 1 δ (Nat.coprime_one_left p) (weighted_pullback_self one_pos) (mul_one 1)
        (.one_left _) (by simpa using h)⟩
  obtain ⟨ν, nu⟩ : ∃ ν : T.G →* transform_compatible D.n ℂ, ∀ g, ν g = intermediate_field_of_polynomial_hypotheses (o.mat g) := ⟨(Rat.castHom ℂ).mapMatrix.toMonoidHom.comp o.mat, fun _ => rfl⟩
  choose d₀ hk using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have m768693 : ∀ g, o.mat g⁻¹ = (o.mat g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lv : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1 := fun g => by simpa using is.norm_kronecker_eq_mul g
  have ex : ∀ s ∈ inv_height_bound_iff_mul_mem '' (D.norm_kronecker_eq_mul M : Set (matrix_transformation_group D.n)), ∃ g ∈ m.Γ, ν g = intermediate_field_of_polynomial_hypotheses s := by
    rintro _ ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, exists_intertwining_congruence_element h⟩
    exact ⟨g, (lv g).2 ⟨γ, h, e⟩, (nu g).trans (congrArg intermediate_field_of_polynomial_hypotheses e)⟩
  have ΓK : ∀ S, m.Γ ≤ K ν S := fun S =>
    have : ∀ g ∈ m.Γ, LabelledRowArray S (ν g) := fun g h => by obtain ⟨γ, -, e⟩ := (lv g).1 h; rw [nu, e]; exact labelled_rows_of_integral_transform _
    fun g h => ⟨this g h, this _ (inv_mem h)⟩
  have op : ∀ S (c : ℕ), 0 < c → m.Γ ⊓ J ν S c ∈ T.Op := fun S c c0 => (o.op _).2 ⟨M * c, mul_pos M0 c0, fun g γ h e => by
    obtain ⟨a, b⟩ := ((canonical_heights D _).1 γ).1 h
    have q := (lv g).2 ⟨γ, Subgroup.subset_closure ⟨a, fib_100.conjugate_period_lattice_of_dvd_1 (dvd_mul_right _ _) b⟩, e⟩
    choose Y z using fib_100.conjugate_period_lattice_of_dvd_1 (dvd_mul_left c M) b
    refine ⟨q, ΓK S q, _, labelled_rows_of_integral_transform (of Y), ?_⟩
    rw [nu, e, integral_matrix_cast_eq, integral_matrix_cast_eq, ← sub_eq_iff_eq_add']
    ext x y
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (z x y)⟩
  have galois_valuation_estimate : ∀ S c, c ∈ S → ((m.Γ ⊓ J ν S c).subgroupOf m.Γ).Normal := fun S c h =>
    ⟨fun a b g => ⟨(g * a * g⁻¹).2, conjugate_mem_congruence_subgroup h (ΓK S g.2) b.2⟩⟩
  have coordinate_bilinear_form : ∀ {p} {v : PadicComplexValuation p} {g}, (scaled_mul_mem_filtration D.L ℂ).det⁻¹ ∈ v.V → LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses (o.mat g)) → g ∈ K ν v.V.toSubring :=
    fun k h => ⟨nu _ ▸ h, by rw [nu, m768693]; exact det_pairing_change_frame k (hk _) h⟩
  let Z : Subgroup T.G := ⟨⟨⟨{g | Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω)}, fun a b => by simpa using Commute.mul_left a b⟩, by simp⟩,
    fun {g} a => show Commute _ _ from m768693 g ▸ exists_form_preserving_matrix (hk g) a⟩
  let Y : Subgroup T.G := ⟨⟨⟨{g | ∀ a ∈ 𝔱, o.mat g *ᵥ a = a}, fun a b x h => by rw [map_mul, ← mulVec_mulVec, b x h, a x h]⟩, by simp⟩,
    fun {g} a x h => by conv_lhs => rw [← a x h, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {g} {l : _ → ℂ}, (∀ j, intermediate_field_of_polynomial_hypotheses (o.mat g) *ᵥ ρ.e j = l j • ρ.e j) → ∀ N j, intermediate_field_of_polynomial_hypotheses (o.mat (g ^ N)) *ᵥ ρ.e j = l j ^ N • ρ.e j :=
    fun e N j => by rw [← nu, map_pow, nu]; exact pow_mul_vec_of_eigenvector (e j) N
  intro r hr partial_derivative_relations W lw _ ope_100
  obtain ⟨w, rfl⟩ : ∃ w : PadicComplexValuation r, w.V = W := ⟨⟨W, lw⟩, rfl⟩
  have tr : ∀ h, has_scaled_derivative_denominators 𝔱 h → ∃ δ, Gal_100 w 𝔱 M h δ :=
    tor D _ 𝔱 M R ⟨sd, one.1, sd.2.2, derivation_residue_set.2.1⟩ M0 conjugate_orbit_condition r hr (by omega) _ lw lw (PolynomialMethods.M.weight_splitting_restrict ope_100 (by omega))
  obtain ⟨⟨h_le_1938, b, b'⟩, exists_bounded_integer_kernel_generators, exists_uniform_correspondence_bound_1⟩ := fr r w hr partial_derivative_relations
  have c0 := m.op.2 _ (op w.V.toSubring r hr.pos)
  have c1 : (m.Γ ⊓ J ν w.V.toSubring r).relIndex m.Γ ≤ r ^ (D.n * D.n) := by
    have := Fact.mk hr
    choose γ _ e using fun g : m.Γ => (lv g).1 g.2
    refine (Nat.card_le_card_of_injective (fun q (x : Fin D.n × Fin D.n) => (((γ q.out).1 x.1 x.2 : ℤ) : ZMod r)) fun q q' h =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ?_)).trans_eq (by simp)
    choose Y z using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h (x, y))
    have f : ν q'.out = ν q.out + (r : ℂ) • intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (of Y)) := by
      rw [nu, nu, e, e, integral_matrix_cast_eq, integral_matrix_cast_eq, integral_matrix_cast_eq, ← sub_eq_iff_eq_add']
      ext x y
      simpa using congrArg (Int.cast : ℤ → ℂ) (z x y)
    exact ⟨(q.out⁻¹ * q'.out).2, ΓK _ (q.out⁻¹ * q'.out).2, _, (ΓK _ q.out.2).2.mul (labelled_rows_of_integral_transform (of Y)), show ν (q.out.1⁻¹ * q'.out.1) = _ by
      rw [map_mul, f, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩
  refine PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.eventually_ring_hom_of_prime_condition (PolynomialMethods.M.eventually_prime_gt (PolynomialMethods.mem_succ_of_bounded_iteration F r))) (fun p v hp pl δ Δ hΔ hδ => ?_) le_rfl
  have := transfer_invariant_valuation_predicate.exi_103 (R := r) (show 65536 ≤ r by omega)
  have := transfer_invariant_valuation_predicate.mul R n0 n0
  have := transfer_invariant_valuation_predicate.pow r (a := r) (c := D.n * D.n)
  have pr : r < p := by omega
  have pc := c1.trans_lt (show _ < p by omega)
  obtain ⟨⟨pM, a, a'⟩, k, h_arg_12197⟩ := fr p v hp (by omega)
  have u := fun σ τ => mv (v := v) hp (PolynomialMethods.AckermannBounds_1.dependent_inv (transfer_invariant_valuation_predicate.dependent_sub (uniform_bound_self_adjoint_integral_matrix σ) (uniform_bound_self_adjoint_integral_matrix τ))) (by omega)
  have sp : ∀ j (A B : transform_compatible D.n ℂ), (∀ s ∈ inv_height_bound_iff_mul_mem '' (D.norm_kronecker_eq_mul M : Set (matrix_transformation_group D.n)), LabelledRowArray v.V.toSubring (A * intermediate_field_of_polynomial_hypotheses s * B)) →
      LabelledRowArray v.V.toSubring (A * intermediate_field_of_polynomial_hypotheses (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := recursive_bound_iff_norm_le D M R sd mul_mem_both inu_100 j
    rw [q, show intermediate_field_of_polynomial_hypotheses (∑ γ ∈ S, c γ • inv_height_bound_iff_mul_mem γ) = ∑ γ ∈ S, (c γ : ℂ) • intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv hp (PolynomialMethods.M.exists_bounded_annihilator_rat (m γ w).2) (by omega)) x y
  have co := (Nat.coprime_primes hr hp).2 pr.ne
  have scaled_observable_family := (Nat.coprime_of_lt_prime M0.ne' pM hp).symm
  have coordinate_relation_splitting := fun j => pow_mem (natCast_mem w.V.toSubring r) j
  have reindex_sigma_of_admissible : ∀ j, Ari_100 m (m.Γ ⊓ J ν w.V.toSubring (r ^ j)) ∧ ¬ p ∣ (m.Γ ⊓ J ν w.V.toSubring (r ^ j)).relIndex m.Γ := fun j => by
    have q := op w.V.toSubring _ (pow_pos hr.pos j)
    rw [Nat.cast_pow] at q
    have := galois_valuation_estimate _ _ (natCast_mem w.V.toSubring r)
    exact ⟨⟨q, inf_le_left, galois_valuation_estimate _ _ (coordinate_relation_splitting j)⟩, fun d => (hp.dvd_mul.1 (exists_common_coordinate_indexing hp (galois_valuation_estimate _ _ (coordinate_relation_splitting j)) (m.op.2 _ q) (fun γ h => ⟨pow_mem h _, by
      rw [pow_mul]; exact prime_power_mem_higher_level (((m.Γ ⊓ J ν w.V.toSubring r).subgroupOf m.Γ).pow_index_mem ⟨γ, h⟩).2 j⟩) d)).elim
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero c0) pc) fun d => Nat.not_dvd_of_pos_of_lt hr.pos pr (hp.dvd_of_dvd_pow d)⟩
  have h_le_1603 : m.Γ ≤ Δ ⊓ Z := fun g h => by
    obtain ⟨γ, h, e⟩ := (lv g).1 h
    exact ⟨(hΔ g).2 (e ▸ ⟨⟨0, exists_intertwining_congruence_element h⟩, det_bound_one ▸ equivalent_of_conjugate_lattices (((canonical_heights D M).1 γ).1 h).2⟩), show Commute _ _ from
      e ▸ (coordinate_map_mul_vec ..).symm.trans ((congrArg pairing_condition_of_abs_det_le (commute_of_commute_ad map_ring_bifiltration_exp_mul_exp lie_word_functional_list h ρ.exists_common_valuation_denominator.2.1)).trans (coordinate_map_mul_vec ..))⟩
  have norm_sq_mul_pow_le_sum_of_squares : ∀ η ∈ Δ ⊓ Z, ∃ j, LabelledRowArray w.V.toSubring ((r : ℂ) ^ j • ν η) ∧ LabelledRowArray w.V.toSubring ((r : ℂ) ^ j • ν η⁻¹) := fun η h =>
    ((hΔ η).1 h.1).1.imp fun j h => by rw [nu, nu, m768693, ← Nat.cast_pow]; exact ⟨scaled_pullback_row_array h, scaled_pullback_row_array (exists_left_inverse_pullback h)⟩
  have h_loc_15450 := fun i => h_arg_12197 _ _ (hδ i).1
  have coordinate_derivations := fun i => labelled_rows_of_weighted_pullback (v := w) hr co.symm (h_loc_15450 i).1
  have h_loc_3762 := fun i => coordinate_bilinear_form exists_bounded_integer_kernel_generators ((coordinate_derivations i).le hermitian_subring_le)
  choose x hx x1 deformed_anticommutator using fun i => exists_paired_eigenvalues ρ (h_loc_15450 i).1 (hδ i).1.2.1
  have lm : ∀ σ, ∀ η ∈ Δ ⊓ Z, ∀ β, rectangular_matrix_condition ρ v σ (o.mat β) → rectangular_matrix_condition ρ v σ (o.mat (η * β)) := fun σ η h β ⟨⟨d, c, e⟩, f, n⟩ => by
    obtain ⟨j, q⟩ := ((hΔ η).1 h.1).1
    have z := coordinate_bilinear_form k ((labelled_rows_of_weighted_pullback hp (co.pow_left j) q).le hermitian_subring_le)
    refine ⟨⟨_, (co.pow_left j).mul_left c, by rw [map_mul, mul_assoc]; exact weighted_pullback_comp q e⟩, ?_,
      fun y => n (nu _ ▸ ((mul_mem_cancel_left z).1 (coordinate_bilinear_form k y)).1)⟩
    rw [map_mul, matrix_lift_mul_2, ← mul_assoc, field_element_factorization h.2, mul_assoc, ← nu η]; exact z.1.mul f
  have lie_hom_of_commutator : ∀ {σ β}, β ∈ ρ.H v.V p M σ → rectangular_matrix_condition ρ v σ β := fun h => ⟨⟨1, p.coprime_one_left, (one_mul p).symm ▸ h.1⟩, (mem_pullback_iff_1.1 h).2.2.2⟩
  have key : ∀ i β, o.mat β ∈ ρ.H v.V p M (ρ.J (Fin.cast o.can.2 i)) → ∀ η ∈ Δ ⊓ Z, ∀ j, ∃ γ ∈ m.Γ ⊓ J ν w.V.toSubring (r ^ j),
      β * (γ * η) * β⁻¹ ∈ Δ ⊓ Z := fun s β h η g j => by
    obtain ⟨S, ConvexCoordinateChart, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := lie_102 ρ k norm_lt_one_of_trace_bounds curve_point_vanishing_of_fiber_hypotheses i h_loc_4884 a a' u hp (hr.two_le.trans_lt pr).ne' (ρ.J (s.cast o.can.2))
    choose! y hy using fun s (h : ∃ β : T.G, ConvexCoordinateChart (o.mat β) s) => h
    have q := lie_hom_of_commutator (m768693 β ▸ inv_mem_level_subgroup k h)
    obtain ⟨γ, c, z⟩ := symmetric_transform_components (P := K ν v.V.toSubring) (𝓗 := {β | rectangular_matrix_condition ρ v _ (o.mat β)}) hp (fun β h => ⟨fun γ g => lm _ _ (h_le_1603 g) β h,
      by_contra fun n => h.2.2 (labelled_rows_of_lift k (hk β) fun j => sp j _ _ fun s c => by
        obtain ⟨g, c, e⟩ := ex s c
        rw [← e, ← m768693, ← nu, ← nu, ← map_mul, ← map_mul]
        exact (not_not.1 fun z => n ⟨g, c, z⟩).1)⟩) (Finset.card_image_le.trans s1) (fun β h =>
      let ⟨s, c, e⟩ := s2 _ h; ⟨_, Finset.mem_image_of_mem y c, coordinate_bilinear_form k (by rw [map_mul, m768693]; exact mul_vec_eq_zero_of_det_ne_zero _ _ s (hy s ⟨β, e⟩) e)⟩)
      (fun N n e => (hδ s).2 N ((T.up _ (op v.V.toSubring _ (mul_pos hp.pos hp.pos))).1 N fun γ g => (e γ g.1).2 fun β ⟨⟨d, c, f⟩, _⟩ => by
        simpa using (conjugate_mem_level_1 (η := β⁻¹) (g := γ) (one_mem _) (by rw [nu, m768693]; exact scaled_row_array_mem hp c (exists_left_inverse_pullback f))
          (by rw [inv_inv, nu]; exact scaled_row_array_mem hp c f) (by simpa using g.2)).1) n fun γ g g' => by
        have z := (e γ g').1 g _ (lie_hom_of_commutator (h_loc_15450 s))
        obtain ⟨γ', c, f⟩ := (lv γ).1 g'
        have q := mul_mem_local_subgroup map_ring_bifiltration_exp_mul_exp lie_word_functional_list c (h_loc_15450 s)
        rw [← f, ← map_mul] at q
        obtain ⟨γ', c, f⟩ := exists_witness_of_equiv_pullbacks hp scaled_observable_family (j := 1) (j' := 1) ((pow_one p).symm ▸ (h_loc_15450 s).1) ((pow_one p).symm ▸ q.1)
          (eqv_trans (h_loc_15450 s).2.1 (eqv_symm q.2.1)) (by rw [← m768693, ← map_mul, ← nu, ← mul_assoc]; exact z.1)
          (by rw [← m768693, ← map_mul, ← nu]; simpa [mul_assoc] using z.2)
        exact (lv _).2 ⟨γ', c, by rw [mul_assoc, map_mul, f, m768693, ← mul_assoc, inv_mul_of_weighted_pullback (hk _), one_mul]⟩)
      (reindex_sigma_of_admissible j).1.2.2 (reindex_sigma_of_admissible j).2 _ q _ (lm _ _ g _ q)
    have g' := mul_mem (h_le_1603 c.1) g
    refine ⟨γ, c, (hΔ _).2 ?_, Z.mul_mem (Z.mul_mem h.2.2.1 g'.2) (Z.inv_mem h.2.2.1)⟩
    rw [map_mul, map_mul, m768693]
    refine mat_100 (v := v) hp scaled_observable_family hr h.1 ((hΔ _).1 g'.1) ?_
    rw [← m768693, ← map_mul, ← map_mul, ← nu]
    simpa only [inv_inv, mul_assoc] using z.1
  refine ⟨Δ ⊓ Z, inf_le_left, K ν w.V.toSubring, fun j => J ν w.V.toSubring (r ^ j), ⟨le_antisymm (fun g h => ?_) (le_inf h_le_1603 (ΓK _)), h_loc_3762,
    ⟨antitone_nat_of_succ_le fun j => pow_succ (r : ℂ) j ▸ abs_mul_symplectic_le (natCast_mem _ r), fun j => ⟨fun _ h => h.1, fun _ k _ => conjugate_mem_congruence_subgroup (coordinate_relation_splitting j) k⟩⟩,
    fun s η h => ⟨key s _ (h_loc_15450 s) η h, (key s _ (m768693 _ ▸ inv_mem_level_subgroup k (h_loc_15450 s)) η h 0).imp fun γ c => ⟨c.1.1, by simpa using c.2⟩⟩,
    fun η h j => let ⟨c, e, e'⟩ := norm_sq_mul_pow_le_sum_of_squares η h; ⟨c + c + j, fun g q => conjugate_mem_level_1 (coordinate_relation_splitting j) e e' (by rwa [← pow_add, ← pow_add])⟩, fun j => ?_,
    fun η h η' h' N is_compatible_lie_extension => ?_, fun s N is_compatible_lie_extension => by_contra fun n => ?_⟩, reindex_sigma_of_admissible⟩
  · obtain ⟨⟨j, q⟩, e⟩ := (hΔ g).1 h.1.1
    obtain ⟨γ, c, f⟩ := exists_witness_of_equiv_pullbacks hr (Nat.coprime_of_lt_prime M0.ne' h_le_1938 hr).symm (j := 0) (weighted_pullback_self one_pos) q (eqv_symm e)
      (by rw [inv_one, one_mul, ← nu]; exact h.2.1) (by rw [mul_one, ← m768693, ← nu]; exact h.2.2)
    exact (lv g).2 ⟨γ, c, f.trans (one_mul _)⟩
  · choose N is_compatible_lie_extension e using fun s => exists_uniform_representation_parameters hr (h_loc_3762 s) (nu _ ▸ coordinate_derivations s)
    refine ⟨(∏ s, N s) * r ^ j, mul_pos (Finset.prod_pos fun s _ => is_compatible_lie_extension s) (pow_pos hr.pos j), fun s => ?_⟩
    obtain ⟨c, f⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ s)
    rw [f, pow_mul, pow_mul]
    exact prime_power_mem_higher_level (pow_mem (e s) c) j
  · obtain ⟨c, c1, c2⟩ := norm_sq_mul_pow_le_sum_of_squares η h
    obtain ⟨c', curve_point_vanishing_of_fiber_hypotheses, -⟩ := norm_sq_mul_pow_le_sum_of_squares η' h'
    have definable_of_reindexed_polynomials := fun s j => pow_mem (dq h_loc_19501 h_loc_2057 (hx s) (labelled_row_array_rat_cast _) j) N
    choose κ hκ using fun z : _ × _ × _ => matrix_comparison_of_valuative_condition hr w (Alg_100.inv_mem (Alg_100.sub_mem (definable_of_reindexed_polynomials z.1 z.2.1) (definable_of_reindexed_polynomials z.1 z.2.2)))
    refine ⟨∑ z, κ z + (c' + c), fun γ g s e q j l z => ?_⟩
    have off : ∀ y y', y ≠ y' → (E' * ν s * E) y y' ∈ w.V := fun y y' n => by
      have gen : ∀ {A : transform_compatible D.n ℂ} {l : _ → ℂ}, (∀ j, A *ᵥ ρ.e j = l j • ρ.e j) → l (t y) ≠ l (t y') →
          (E' * ν s * E) y y' = (l (t y) - l (t y'))⁻¹ * (E' * (A * ν s - ν s * A) * E) y y' := fun f n => by
        rw [dg _ _ f, mul_sub, sub_mul, Matrix.sub_apply, is_algebraic_of_mem_adjoin_1 i, siegel_lattice_integrality i, mul_comm _ (_ ∘ t <| y'), ← sub_mul]
        exact (inv_mul_cancel_left₀ (sub_ne_zero.2 n) _).symm
      by_cases f : (t y).1 = (t y').1
      · obtain ⟨j, f⟩ : ∃ j, x j (t y) ^ N ≠ x j (t y') ^ N := by_contra fun z => not_all_one_on_fiber ρ inu_100 _ _ (fun j => exists_uniform_valuation_bound_of_is_algebraic (hx j) (N * 2))
          (fun j => ⟨j.cast o.can.2.symm, fun c => eigenvalue_pow_ne_one ρ (hδ _).1 (hx _) (by omega)⟩) (t y).1 fun j c => (pow_mul _ _ _).trans
            (exi_200 (f := fun c => x j ((t y).1, c) ^ N) (by simp [x1]) (by simp [← mul_pow, deformed_anticommutator]) (fun q => n (t.injective (Prod.ext f q)))
              ((not_not.1 (not_exists.1 z j)).trans (by rw [f])) c)
        obtain ⟨-, X, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := q j
        obtain ⟨c₀, eva_104⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ (j, t y, t y')))
        have := mul_mem (hκ (j, t y, t y')) ((b'.mul ((bracket_quadratic_form_le.mul (((curve_point_vanishing_of_fiber_hypotheses.mul (ΓK _ g).1).mul c1).mul (pow_mem (h_loc_3762 j) N).1)).smul (coordinate_relation_splitting c₀))).mul b y y')
        rw [gen (exists_uniform_valuation_bound_of_is_algebraic (hx j) N) f, ← nu, ← map_mul, show δ j ^ N * s = δ j ^ N * s * (δ j ^ N)⁻¹ * s⁻¹ * (s * δ j ^ N) by group, map_mul, definable_formula_exists_arrays,
          add_mul, one_mul, map_mul, add_sub_cancel_left, e, map_mul, map_mul, eva_104]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul] at this ⊢
        convert this using 1; ring
      · rw [gen ρ.exists_common_valuation_denominator.2.2 (ρ.exists_common_valuation_denominator.1.ne f), ← integral_matrix_cast_eq, nu, ← matrix_lift_mul_2, ← matrix_lift_mul_2,
          (show Commute (o.mat s) _ from (e ▸ mul_mem (mul_mem h' (h_le_1603 g)) h : s ∈ Δ ⊓ Z).2).eq]
        simp
    obtain ⟨y, hy, -⟩ := exists_paired_eigenvalues ρ (hk _) (Y.inv_mem (Y.pow_mem (x := δ j) (hδ j).1.2.1 l))
    refine (mul_mem_cancel_left (inv_mem (pow_mem (h_loc_3762 j) l))).1 (coordinate_bilinear_form exists_bounded_integer_kernel_generators (integral_ray_mem i hr b b' (c := c + c) (fun y y' n => ?_) fun l' => ?_))
    · rw [map_mul, matrix_lift_mul_2, dg _ _ hy, is_algebraic_of_mem_adjoin_1 i, ← nu]
      exact mul_mem (dq b b' hy (nu _ ▸ (pow_mem (h_loc_3762 j) l).2) _) (off y y' n)
    · have := (c2.mul (pow_mem z l').1).mul c1
      rwa [smul_mul_assoc, smul_mul_smul_comm, ← pow_add, ← map_mul, ← map_mul, conj_pow, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left, map_pow, nu] at this
  set σ := ρ.J (s.cast o.can.2)
  obtain ⟨_, h⟩ := tr _ (scaled_denominators_of_embedding ρ σ)
  obtain ⟨τ, rfl⟩ := (o.inj.2 _).2 ⟨_, (exists_uniform_correspondence_bound_1 _ _ h).1⟩
  have h_mem_1349 : τ ∈ Δ ⊓ Z := ⟨(hΔ _).2 ⟨h.1, h.2.2.1⟩, (exists_uniform_correspondence_bound_1 _ _ h).2.2.1⟩
  obtain ⟨y, hy, -⟩ := exists_paired_eigenvalues ρ (hk τ) h.2.1
  have n := fun η h => (not_not.1 fun z => n ⟨η, h, z⟩).1
  have := exists_finite_fixed_set (lie_normalizer_bound D M M0 lie_word_functional_list inu_100) (A := ν (δ s ^ N)) (h := ρ.e (σ, 1)) (fun z c => by
    obtain ⟨g, c, e⟩ := ex z c
    have q := valuation_matrix_approximation i hr b b' (g := ν (g⁻¹ * δ s ^ N * g)) ((h_loc_2057.mul (nu _ ▸ labelled_row_array_rat_cast _)).mul h_loc_19501) (fun j => valuation_coordinate_formula ρ h hy (t j)) fun l =>
      ⟨_, _, n _ (mul_mem (pow_mem h_mem_1349 l) (h_le_1603 (inv_mem c))), n _ (mul_mem (inv_mem (pow_mem h_mem_1349 l)) (h_le_1603 (inv_mem c))), fun A f => by
        rw [f.trans ((nu _).trans (dg _ _ (exists_uniform_valuation_bound_of_is_algebraic hy l))).symm]
        simp only [← map_mul]
        exact ⟨congrArg ν (by group), congrArg ν (by group)⟩⟩
    have q' := (height_coordinates_eq_mul_vec (hk (g⁻¹ * δ s ^ N * g))).adjoint_matrix_eq (pullback_factor_mul_inv (hk _)) (ρ.e (σ, 1))
    rw [dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp), ← nu] at q'
    have q' := ad_injective_1 D.mem (q'.trans ((congrArg (· * intermediate_field_of_polynomial_hypotheses (o.mat (g⁻¹ * δ s ^ N * g))⁻¹) q.eq).symm.trans (by
      rw [mul_assoc, nu, pullback_factor_mul_inv (hk _), mul_one]
      exact (dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp)).symm)))
    rw [← e]
    conv_rhs => rw [← q']
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]) (ρ.e (σ, 0))
  rw [ad_mul_vec_eq_neg_swap, ρ.wt, mulVec_neg, neg_inj, mulVec_smul, nu, exists_uniform_valuation_bound_of_is_algebraic (hx s)] at this
  exact eigenvalue_pow_ne_one ρ (hδ s).1 (hx s) is_compatible_lie_extension zero_ne_one (smul_left_injective ℂ (ρ.e.ne_zero (σ, 0)) (by simpa using this))

end finite_scale_index.valued_number_field_extension_property.X
