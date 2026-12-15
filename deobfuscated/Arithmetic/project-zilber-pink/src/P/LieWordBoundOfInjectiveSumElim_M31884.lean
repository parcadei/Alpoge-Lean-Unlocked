import P.ExistsBoundedAnnihilatorOfAeval_M30289
import P.ScaledMulMemFiltration_M84421

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.A
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms
open W (theta_relation_ideal_1 matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over valuative_differential_condition bounded_presentation_embedding)
variable {D₀ D : IsHypersurfacePresentation} {e e' f ω : transform_compatible D.n ℝ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}

variable (D) in
def lie_coordinate_transform (e : transform_compatible D.n ℝ) : Prop := ind_102 D e ∧ e * e = e ∧ e ≠ 0 ∧ ∀ ω, ind_102 D ω → ∃ c : ℝ, ω * e = c • e
lemma homogeneous_relation_matrix {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.ext fun i j => by
  simpa using congrFun (h (Pi.single j 1)) i
lemma polynomial_system_mul (a : ind_102 D e) (b : ind_102 D f) : ind_102 D (e * f) := fun x => by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
lemma commute_base_point (a : ind_102 D ω) : ωᵀ * finite_type_of_open_fiber_point D.L D.y₀ = finite_type_of_open_fiber_point D.L D.y₀ * ω := by
  have : Commute (affine_map_intertwines D.L D.y₀) ω := (Commute.one_left ω).add_left (((show Commute _ ω from a D.y₀).pow_left 2).smul_left _)
  rw [finite_type_of_open_fiber_point, mul_neg, neg_mul, ← mul_assoc, a.scaled_mul_mem_filtration, mul_assoc, mul_assoc, this.eq]
lemma mem_span_of_matrix_system (a : ind_102 D ω) : ω ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support
  rw [show ω = ∑ k ∈ s, b k • bifiltration_and_deriv_compatibility_of_over (ω.map (b.coord k)) from Matrix.ext fun i j => by
    rw [Matrix.sum_apply, ← b.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z => Matrix.ext fun i j => ?_, rfl⟩)
  have := congrArg (b.coord k) (congrFun (congrFun (a (cartier_operator_of_perfect_field z)) i) j)
  simp only [ad_rat_cast_2, mul_apply, exists_positive_trace_ratio, map_apply, mul_comm (ω _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm] using this.symm
lemma lie_coordinate_transform.mul_vec_eq_zero_iff_of_intertwining (a : lie_coordinate_transform D e) (b : lie_coordinate_transform D e') (n : e ≠ e') : e * e' = 0 := by
  obtain ⟨c, h⟩ := b.2.2.2 e a.1
  obtain ⟨c', h'⟩ := a.2.2.2 e' b.1
  have k : ∀ {e e' : transform_compatible D.n ℝ} {c : ℝ}, e * e = e → e * e' = c • e' → e * e' ≠ 0 → e * e' = e' := fun {e e' c} p q z => by
    have : c • (e * e') = c • e' := by rw [← mul_smul_comm, ← q, ← mul_assoc, p]
    exact smul_right_injective _ (fun o => z (by rw [q, o, zero_smul])) this
  exact by_contra fun z => n ((k b.2.1 h' (a.1.commute_local_parameter_pow b.1 ▸ z)).symm.trans ((b.1.commute_local_parameter_pow a.1).trans (k a.2.1 h z)))
lemma lie_coordinate_transform.lie_102 {r : ℕ} {f : Fin r → transform_compatible D.n ℝ} (a : ∀ i, lie_coordinate_transform D (f i)) (b : lie_coordinate_transform D e) :
    (∑ i, f i) * e = (Nat.card {i // f i = e} : ℝ) • e := by
  classical
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => if f i = e then e else 0) fun i _ => by
    split_ifs with c; exacts [c ▸ (a i).2.1, (a i).mul_vec_eq_zero_iff_of_intertwining b c], ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]
lemma exists_approx_of_decomposition_invariant : ∀ k (f : transform_compatible D.n ℝ), f.rank = k → ind_102 D f → f * f = f → f ∈ AddSubmonoid.closure {e | lie_coordinate_transform D e} := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro f r a s
  by_cases z : f = 0
  · exact z ▸ zero_mem _
  by_cases p : ∀ ω, ind_102 D ω → ∃ c : ℝ, ω * f = c • f
  · exact AddSubmonoid.subset_closure ⟨a, s, z, p⟩
  push Not at p
  obtain ⟨ω, w, p⟩ := p
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def D.mem) (commute_base_point w)
  have m : ∀ t, ind_102 D (c.E t) := fun t x => (c.exists_ring_maps_with_nilpotent_images c (φ := id) (fun t _ v h => by
    rw [mulVec_mulVec, ← w, ← mulVec_mulVec, h, mulVec_smul]; rfl) fun x => if x = t then 1 else 0).symm
  have q : ∀ t, c.E t * c.E t = c.E t := fun t => homogeneous_relation_matrix fun v => by rw [← mulVec_mulVec, c.spectral_projection_fixes_eigenvector (c.mul_vec_projection_eq_smul t v)]
  rw [show f = ∑ t ∈ c.s, c.E t * f from homogeneous_relation_matrix fun v => by simp only [sum_mulVec, ← mulVec_mulVec, c.sum_mul_vec_eq_self]]
  refine sum_mem fun t _ => ih _ (r ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => p t (homogeneous_relation_matrix fun v => ?_))) _ rfl
    (polynomial_system_mul (m t) a) (by rw [mul_assoc, ← mul_assoc f, a.commute_local_parameter_pow (m t), mul_assoc, s, ← mul_assoc, q])
  · rw [(m t).commute_local_parameter_pow a, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, h⟩ := h.ge ⟨v, rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← show (c.E t * f) *ᵥ u = f *ᵥ v from h, ← mulVec_mulVec, c.mul_vec_projection_eq_smul]
lemma exists_hypersurface_presentation (D : IsHypersurfacePresentation) : ∃ (r : ℕ) (e : Fin r → transform_compatible D.n ℝ), (∀ i, lie_coordinate_transform D (e i)) ∧ ∑ i, e i = 1 ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  obtain ⟨l, p, s⟩ := AddSubmonoid.exists_list_of_mem_closure (exists_approx_of_decomposition_invariant (D := D) _ 1 rfl (fun x => by simp) (one_mul 1))
  have a : ∀ i, lie_coordinate_transform D (l.get i) := fun i => p _ (l.get_mem i)
  have s' : ∑ i, l.get i = 1 := by rw [← s, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨_, l.get, a, s', fun i j n => (a i).mul_vec_eq_zero_iff_of_intertwining (a j) fun h => n ?_⟩
  have := lie_coordinate_transform.lie_102 a (a j)
  rw [s', one_mul] at this
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (Nat.cast_eq_one.1 (smul_left_injective ℝ (a j).2.2.1
    (this.symm.trans (one_smul ℝ _).symm)))).1.elim (⟨i, h⟩ : {i // l.get i = l.get j}) ⟨j, rfl⟩)
structure Sc (D₀ D : IsHypersurfacePresentation) (π : Matrix (Fin D.n) (Fin D₀.n) ℝ) (e : transform_compatible D.n ℝ) (s : Matrix (Fin D₀.n) (Fin D.n) ℝ) : Prop where
  zero_free_polydisc_iff_ring_bifiltration : π * s = e
  f670928 : e * π = π
  matrix_transform_bound_mono_1 : s * e = s
  ad : ∀ u, ad D.L ℝ (π *ᵥ u) = π * ad D₀.L ℝ u * s
  pm : lie_coordinate_transform D₀ (s * π)
lemma surjective_aeval_of_presentation_equiv {N X : ℕ} (b : bounded_presentation_embedding D₀ D ι N X) (a : lie_coordinate_transform D e) (v : complex_coordinate_condition D.n ℝ) : ∃ u, (e * exists_positive_trace_ratio ι) *ᵥ u = e *ᵥ v :=
  (mul_vec_mem_of_generators (W := (LinearMap.range (e * exists_positive_trace_ratio ι).mulVecLin).comap e.mulVecLin)).2
    (fun x hx => by
      induction b.2.2.2.2.2 hx using Submodule.span_induction with
      | mem x m =>
        obtain ⟨ω, x, w, rfl⟩ := m
        have w' : ind_102 D (exists_positive_trace_ratio ω) := ind_102.map (fun z => (w z).symm) (Rat.castHom ℝ)
        obtain ⟨c, k⟩ := a.2.2.2 _ w'
        refine ⟨c • cartier_operator_of_perfect_field x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, ← lifted_matrix_mul_vec, ← lifted_matrix_mul_vec, mulVec_mulVec _ e, a.1.commute_local_parameter_pow w', k, mulVec_smul, smul_mulVec, mulVec_mulVec]
      | zero => exact (show cartier_operator_of_perfect_field 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
      | add x y _ _ p q => exact perfect_field_map_add x y ▸ add_mem (p trivial) (q trivial)
      | smul c x _ p => exact (show cartier_operator_of_perfect_field (c • x) = (c : ℝ) • cartier_operator_of_perfect_field x from funext fun _ => Rat.cast_mul _ _) ▸
          Submodule.smul_mem _ _ (p trivial)) mem_derivation_residue_set_top
lemma adjoint_projection_identity {π κ : Matrix (Fin D.n) (Fin D₀.n) ℝ} (a : lie_coordinate_transform D e) (exists_injective_matrix_extension : ∀ v, ∃ u, π *ᵥ u = e *ᵥ v) (f670928 : e * π = π)
    (p1 : ∀ u, π * ad D₀.L ℝ u = ad D.L ℝ (κ *ᵥ u) * π) (p2 : ∀ u, ad D.L ℝ (π *ᵥ u) = e * ad D.L ℝ (κ *ᵥ u))
    (mixed_anticommutator_eq_scaled_delta : κ *ᵥ D₀.y₀ ∈ homogeneous_system_of_integral_extension D.L) (exists_rational_intertwiner_of_weight_vanishing : π * affine_map_intertwines D₀.L D₀.y₀ = affine_map_intertwines D.L (κ *ᵥ D₀.y₀) * π) : ∃ s, Sc D₀ D π e s := by
  have u0 := (killing_det_ne_zero (R := ℝ) D₀.mem).isUnit
  have cn : ∀ {A B : Matrix (Fin D₀.n) (Fin D.n) ℝ}, scaled_mul_mem_filtration D₀.L ℝ * A = scaled_mul_mem_filtration D₀.L ℝ * B → A = B := fun k => by
    simpa only [nonsing_inv_mul_cancel_left _ _ u0] using congrArg ((scaled_mul_mem_filtration D₀.L ℝ)⁻¹ * ·) k
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin D₀.n) (Fin D.n) ℝ, scaled_mul_mem_filtration D₀.L ℝ * s = πᵀ * scaled_mul_mem_filtration D.L ℝ := ⟨_, mul_nonsing_inv_cancel_left _ _ u0⟩
  have s1 : ∀ u, s * ad D.L ℝ (κ *ᵥ u) = ad D₀.L ℝ u * s := fun u => cn (neg_injective (by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_neg, ← transpose_ad_mul_eq_neg_mul_ad, ← Matrix.mul_assoc, ← transpose_mul, ← p1,
      transpose_mul, Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, transpose_ad_mul_eq_neg_mul_ad, Matrix.neg_mul, Matrix.mul_assoc]))
  have s2 : s * e = s := cn (by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← a.1.scaled_mul_mem_filtration, ← Matrix.mul_assoc, ← transpose_mul, f670928])
  have ce : ∀ ω : transform_compatible D₀.n ℝ, ind_102 D₀ ω → ∃ c : ℝ, π * (ω * s) = c • e := fun ω w => by
    obtain ⟨c, k⟩ := a.2.2.2 (π * (ω * s)) fun v => by
      obtain ⟨u, k⟩ := exists_injective_matrix_extension v
      have shifted_commutator_sandwich_eq_zero : e * ad D.L ℝ v = e * ad D.L ℝ (κ *ᵥ u) := by rw [← p2, k, a.1.ad]
      have mul_106 : ad D.L ℝ v * π = π * ad D₀.L ℝ u := by rw [p1, ← f670928, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.1, a.1, shifted_commutator_sandwich_eq_zero]
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : s * ad D.L ℝ v = ad D₀.L ℝ u * s := by rw [← s1, ← s2, Matrix.mul_assoc, Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero]
      rw [← Matrix.mul_assoc, mul_106, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← Matrix.mul_assoc ω, ← w, Matrix.mul_assoc]
    exact ⟨c, by rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, s2]⟩
  obtain ⟨c, hc⟩ := ce 1 fun x => by simp
  rw [Matrix.one_mul] at hc
  have c0 : c ≠ 0 := fun z => a.2.2.1 (homogeneous_relation_matrix fun v => by
    have q : finite_type_of_open_fiber_point D₀.L D₀.y₀ * s = πᵀ * finite_type_of_open_fiber_point D.L (κ *ᵥ D₀.y₀) := by
      rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, ← transpose_intertwining_identity D₀.mem, Matrix.neg_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, ← transpose_intertwining_identity mixed_anticommutator_eq_scaled_delta,
        Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, exists_rational_intertwiner_of_weight_vanishing]
    have k : ∀ u w, u ⬝ᵥ finite_type_of_open_fiber_point D₀.L D₀.y₀ *ᵥ s *ᵥ w = (π *ᵥ u) ⬝ᵥ finite_type_of_open_fiber_point D.L (κ *ᵥ D₀.y₀) *ᵥ w := fun u w => by
      rw [mulVec_mulVec, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have map_zeta_ratio_inv_action : ∀ w, s *ᵥ w = 0 := fun w => by_contra fun o => ((fiber_matrix_pos_def D₀.mem).dotProduct_mulVec_pos o).ne' ((k _ w).trans (by
      rw [star_trivial, mulVec_mulVec, hc, z, zero_smul, zero_mulVec, zero_dotProduct]))
    obtain ⟨u, r⟩ := exists_injective_matrix_extension v
    rw [← r, zero_mulVec]
    exact by_contra fun o => ((fiber_matrix_pos_def mixed_anticommutator_eq_scaled_delta).dotProduct_mulVec_pos o).ne' ((k u _).symm.trans (by rw [map_zeta_ratio_inv_action, mulVec_zero, dotProduct_zero])))
  have zero_free_polydisc_iff_ring_bifiltration : π * c⁻¹ • s = e := by rw [Matrix.mul_smul, hc, inv_smul_smul₀ c0]
  have c1 : ind_102 D₀ (c⁻¹ • s * π) := fun u => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1]
  have c2 : c⁻¹ • s * π * (c⁻¹ • s * π) = c⁻¹ • s * π := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, zero_free_polydisc_iff_ring_bifiltration, f670928]
  refine ⟨c⁻¹ • s, zero_free_polydisc_iff_ring_bifiltration, f670928, by rw [Matrix.smul_mul, s2], fun u => by
    rw [p2, ← zero_free_polydisc_iff_ring_bifiltration, Matrix.mul_assoc, Matrix.smul_mul, s1, Matrix.mul_assoc, Matrix.mul_smul (ad _ _ _)], c1, c2, fun z => a.2.2.1 ?_,
    fun ω w => (ce ω w).elim fun d k => ⟨c⁻¹ * d, ?_⟩⟩
  · rw [← a.2.1, ← zero_free_polydisc_iff_ring_bifiltration, Matrix.mul_assoc, ← Matrix.mul_assoc _ π, z, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← c2, ← mul_assoc, w.commute_local_parameter_pow c1, c2, mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ω, ← Matrix.mul_assoc π,
      Matrix.mul_smul ω, Matrix.mul_smul π, k, smul_smul, Matrix.smul_mul _ e, f670928, Matrix.mul_smul]
lemma exists_etale_factorization_1 {N X : ℕ} (b : bounded_presentation_embedding D₀ D ι N X) (a : lie_coordinate_transform D e) : ∃ s, Sc D₀ D (e * exists_positive_trace_ratio ι) e s := by
  have h := hom_intertwines_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have f670928 : e * (e * exists_positive_trace_ratio ι) = e * exists_positive_trace_ratio ι := by rw [← Matrix.mul_assoc, a.2.1]
  have p1 : ∀ u, e * exists_positive_trace_ratio ι * ad D₀.L ℝ u = ad D.L ℝ (exists_positive_trace_ratio ι *ᵥ u) * (e * exists_positive_trace_ratio ι) := fun u => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← a.1, Matrix.mul_assoc]
  have p2 : ∀ u, ad D.L ℝ ((e * exists_positive_trace_ratio ι) *ᵥ u) = e * ad D.L ℝ (exists_positive_trace_ratio ι *ᵥ u) := fun u => by rw [← mulVec_mulVec, a.1.ad]
  have mixed_anticommutator_eq_scaled_delta := mem_homogeneous_system_1 (b.2.2.2.1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  have exists_rational_intertwiner_of_weight_vanishing : e * exists_positive_trace_ratio ι * affine_map_intertwines D₀.L D₀.y₀ = affine_map_intertwines D.L (exists_positive_trace_ratio ι *ᵥ D₀.y₀) * (e * exists_positive_trace_ratio ι) := by
    simp only [affine_map_intertwines, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, p1, Matrix.mul_assoc, p1, Matrix.mul_assoc (ad _ _ _)]
  exact adjoint_projection_identity a (surjective_aeval_of_presentation_equiv b a) f670928 p1 p2 mixed_anticommutator_eq_scaled_delta exists_rational_intertwiner_of_weight_vanishing
lemma lifted_constraint_subspace {N X : ℕ} (s₀ : valuative_differential_condition D₀) (s₁ : valuative_differential_condition D) (b : bounded_presentation_embedding D₀ D ι N X) : ∃ (r : ℕ) (e : Fin r → transform_compatible D.n ℝ)
    (s : Fin r → Matrix (Fin D₀.n) (Fin D.n) ℝ), (∀ i, lie_coordinate_transform D (e i)) ∧ ∑ i, e i = 1 ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, Sc D₀ D (e i * exists_positive_trace_ratio ι) (e i) (s i)) ∧ ∀ f, lie_coordinate_transform D₀ f → Nat.card {i // s i * (e i * exists_positive_trace_ratio ι) = f} * D₀.n = D.n := by
  obtain ⟨r, e, p, e1, o⟩ := exists_hypersurface_presentation D
  choose s hs using fun i => exists_etale_factorization_1 b (p i)
  refine ⟨r, e, s, p, e1, o, hs, fun f hf => ?_⟩
  have k : scaled_mul_mem_filtration D₀.L ℝ * ∑ i, s i * (e i * exists_positive_trace_ratio ι) = (exists_positive_trace_ratio ι)ᵀ * scaled_mul_mem_filtration D.L ℝ * exists_positive_trace_ratio ι := exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, sum_mulVec,
      ad_sum_1, ← one_mul (ad D.L ℝ (exists_positive_trace_ratio ι *ᵥ v)), ← e1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).pm.1.ad, ← (p i).1.ad, mulVec_mulVec, (hs i).ad, ← Matrix.mul_assoc (ad D.L ℝ _), trace_mul_comm _ (s i),
      ← Matrix.mul_assoc (ad D.L ℝ _), ← Matrix.mul_assoc (ad D.L ℝ _), (p i).1, Matrix.mul_assoc (e i),
      ← hom_intertwines_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩, ← mul_assoc, (hs i).pm.1]
    simp only [Matrix.mul_assoc]
  have triple_iterate_le_of_ack_bound : ∀ D : IsHypersurfacePresentation, exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L ℝ := fun D => Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨w, hw⟩ : ∃ w : transform_compatible D₀.n ℚ, exists_positive_trace_ratio w = ∑ i, s i * (e i * exists_positive_trace_ratio ι) := ⟨(scaled_mul_mem_filtration D₀.L ℚ)⁻¹ * (ιᵀ * scaled_mul_mem_filtration D.L ℚ * ι),
    ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) D₀.mem).isUnit).mul_left_cancel (by
      rw [k, ← triple_iterate_le_of_ack_bound, ← matrix_transform_mul_1, mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero D₀.mem).isUnit, matrix_transform_mul_1, matrix_transform_mul_1, triple_iterate_le_of_ack_bound]; rfl)⟩
  have c := lie_coordinate_transform.lie_102 (fun i => (hs i).pm) hf
  generalize Nat.card {i // s i * (e i * exists_positive_trace_ratio ι) = f} = m at c
  have tez_100 : exists_positive_trace_ratio (w - (m : ℚ) • 1) = ∑ i, s i * (e i * exists_positive_trace_ratio ι) - (m : ℝ) • 1 := by
    rw [← hw]; ext i j; simp [exists_positive_trace_ratio, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have twm_100 : ind_102 D₀ (exists_positive_trace_ratio (w - (m : ℚ) • 1)) := fun x => by
    simp only [tez_100, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, (hs _).pm.1 x, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ci : ∀ {x : complex_coordinate_condition D₀.n ℚ}, cartier_operator_of_perfect_field x = 0 ↔ x = 0 := ⟨fun h => funext fun i => Rat.cast_eq_zero.1 (congrFun h i),
    fun h => h ▸ funext fun _ => Rat.cast_zero⟩
  rcases s₀.2 (LinearMap.ker (w - (m : ℚ) • 1).mulVecLin) fun x y h => ci.1 (by
    rw [mulVecLin_apply, ← lifted_matrix_mul_vec, ← real_ad_rat, mulVec_mulVec, ← twm_100, ← mulVec_mulVec, lifted_matrix_mul_vec, ← mulVecLin_apply _ y, ci.2 h, mulVec_zero]) with z | z
  · have u := (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 z)).map (Rat.castHom ℝ).mapMatrix
    exact (hf.2.2.1 (u.mul_right_eq_zero.1 ((congrArg (· * f) tez_100).trans (by rw [sub_mul, c, smul_mul_assoc, one_mul, sub_self])))).elim
  rw [show w - (m : ℚ) • 1 = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z)] at tez_100
  have t := congrArg trace (sub_eq_zero.1 (tez_100.symm.trans (Matrix.map_zero _ Rat.cast_zero)))
  rw [trace_sum, Finset.sum_congr rfl fun i _ => (trace_mul_comm _ _).trans (congrArg trace (hs i).zero_free_polydisc_iff_ring_bifiltration), ← trace_sum, e1, trace_smul,
    trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact_mod_cast t.symm

theorem exists_common_multiple_of_cone_action : polynomial_extension_criterion := by
  rintro D₀ ⟨n, L, a, m⟩ ι ⟨n', L', a', m'⟩ ι' N X N' X' s₀ s₁ s₂ b b' (rfl : n = n')
  obtain ⟨r, e, s, p, e1, o, h, c⟩ := lifted_constraint_subspace s₀ s₁ b
  obtain ⟨r', e', s', p', h_loc_19995, o', h', c'⟩ := lifted_constraint_subspace s₀ s₂ b'
  have n0 : 0 < D₀.n := Nat.pos_of_ne_zero fun z => s₀.1 (funext fun i => (Fin.cast z i).elim0)
  let τ : Fin r ≃ Fin r' := Equiv.ofFiberEquiv (f := fun i => s i * (e i * exists_positive_trace_ratio ι)) (g := fun i => s' i * (e' i * exists_positive_trace_ratio ι')) fun f =>
    (Finite.card_eq.1 (by
      by_cases q : lie_coordinate_transform D₀ f
      · exact Nat.eq_of_mul_eq_mul_right n0 ((c f q).trans (c' f q).symm)
      · exact Eq.trans (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h i.1).pm)⟩))
          (Eq.symm (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h' i.1).pm)⟩))))).some
  have t : ∀ i, s' (τ i) * (e' (τ i) * exists_positive_trace_ratio ι') = s i * (e i * exists_positive_trace_ratio ι) :=
    Equiv.ofFiberEquiv_map (f := fun i => s i * (e i * exists_positive_trace_ratio ι)) (g := fun i => s' i * (e' i * exists_positive_trace_ratio ι')) _
  obtain ⟨g, hg⟩ : ∃ g : transform_compatible n ℝ, g = ∑ i, e' (τ i) * exists_positive_trace_ratio ι' * s i := ⟨_, rfl⟩
  have g1 : ∀ i, g * e i = e' (τ i) * exists_positive_trace_ratio ι' * s i := fun i => by
    rw [hg, Finset.sum_mul, Finset.sum_eq_single i (fun j _ d => by
      rw [← (h j).matrix_transform_bound_mono_1, Matrix.mul_assoc, Matrix.mul_assoc (s j), o j i d, Matrix.mul_zero, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h i).matrix_transform_bound_mono_1]
  have g2 : ∀ i, e' (τ i) * g = e' (τ i) * exists_positive_trace_ratio ι' * s i := fun i => by
    rw [hg, Finset.mul_sum, Finset.sum_eq_single i (fun j _ d => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o' _ _ (τ.injective.ne d.symm), Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      ← Matrix.mul_assoc, (h' _).f670928]
  have lift_compatibility_of_intertwining : ∀ i, g * (e i * exists_positive_trace_ratio ι) = e' (τ i) * exists_positive_trace_ratio ι' := fun i => by
    rw [← (h i).f670928, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, (h' _).zero_free_polydisc_iff_ring_bifiltration, (h' _).f670928]
  have level_subgroup_of_matrix_and_polynomial : ∀ i, s' (τ i) * g = s i := fun i => by
    rw [← (h' _).matrix_transform_bound_mono_1, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, t, Matrix.mul_assoc, (h i).zero_free_polydisc_iff_ring_bifiltration, (h i).matrix_transform_bound_mono_1]
  have gi : g * exists_positive_trace_ratio ι = exists_positive_trace_ratio ι' := by
    rw [← Matrix.one_mul (exists_positive_trace_ratio ι), ← Matrix.one_mul (exists_positive_trace_ratio ι'), ← h_loc_19995, ← τ.sum_comp, τ.sum_comp, h_loc_19995.trans e1.symm, Matrix.sum_mul,
      Matrix.mul_sum, e1.trans h_loc_19995.symm, ← τ.sum_comp, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => lift_compatibility_of_intertwining i
  have i : Is L L' g (∑ i, e i * exists_positive_trace_ratio ι * s' (τ i)) := ⟨by
    rw [Finset.mul_sum, ← h_loc_19995, ← τ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, lift_compatibility_of_intertwining, (h' _).zero_free_polydisc_iff_ring_bifiltration], fun x => by
    rw [show x = ∑ i, (e i * exists_positive_trace_ratio ι) *ᵥ s i *ᵥ x by simp only [mulVec_mulVec, (h _).zero_free_polydisc_iff_ring_bifiltration, ← sum_mulVec, e1, one_mulVec], mulVec_sum, ad_sum_1,
      ad_sum_1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec _ g, lift_compatibility_of_intertwining, (h i).ad, (h' _).ad, Matrix.mul_assoc _ (s' _), level_subgroup_of_matrix_and_polynomial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, lift_compatibility_of_intertwining]⟩
  have mixed_anticommutator_eq_scaled_delta := b.2.2.2.1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  refine ⟨g, ⟨(rank_of_isUnit _ ⟨⟨_, _, i.e, i.e'⟩, rfl⟩).trans (Fintype.card_fin _), rfl, i.h, i.prime_quotient_substitution_relations (a := exists_positive_trace_ratio ι *ᵥ D₀.y₀) (by
    rw [mulVec_mulVec, gi]; exact b'.2.2.2.1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients) (mem_homogeneous_system_1 mixed_anticommutator_eq_scaled_delta) ((orbit_eq_of_mem mixed_anticommutator_eq_scaled_delta).ge analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)⟩, gi, fun ω w => ?_⟩
  have w' : ind_102 ⟨n, L, a, m⟩ (bifiltration_and_deriv_compatibility_of_over ω) := ind_102.map (fun z => (w z).symm) (Rat.castHom ℝ)
  generalize ∑ i, e i * exists_positive_trace_ratio ι * s' (τ i) = g' at i
  refine ⟨g * bifiltration_and_deriv_compatibility_of_over ω * g', mem_span_of_matrix_system fun x => ?_, by rw [mul_assoc, i.e', mul_one]⟩
  have shifted_commutator_sandwich_eq_zero := i.h (g' *ᵥ x)
  have mul_106 : ad L ℝ (g' *ᵥ x) * bifiltration_and_deriv_compatibility_of_over ω = bifiltration_and_deriv_compatibility_of_over ω * ad L ℝ (g' *ᵥ x) := w' _
  rw [i.symm.matrix_evaluations_eq_on_domain] at shifted_commutator_sandwich_eq_zero
  change ad L' ℝ x * _ = _ * ad L' ℝ x
  rw [← mul_assoc, ← mul_assoc, ← shifted_commutator_sandwich_eq_zero, mul_assoc g, mul_106, mul_assoc (g * bifiltration_and_deriv_compatibility_of_over ω), i.symm.h]
  simp only [mul_assoc]

end finite_scale_index.polynomial_differentiation_condition_1.A
