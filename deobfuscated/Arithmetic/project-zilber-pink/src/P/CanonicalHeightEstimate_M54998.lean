import P.ExistsUniformTraceBound_M21989

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.BoundedMatrixComparison
open Matrix finite_scale_index.L
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {U : RootCorootAxioms D.n} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {G : RootCorootAxioms E.n}

theorem linear_map_transfer (φ : ℝ →ₗ[ℚ] ℚ) (a : complex_coordinate_condition D.n ℝ) (b : complex_coordinate_condition D'.n ℝ) : φ ∘ bound_succ_of_transfer e a b = bound_succ_of_transfer e (φ ∘ a) (φ ∘ b) := map_transfer_eq_transfer_map a b φ
theorem eq_of_rat_linear_forms {n : ℕ} {a b : complex_coordinate_condition n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub]; exact sub_eq_zero.2 (congrFun (h φ) i))
variable (e α) in
def rational_coordinate_map_2 : complex_coordinate_condition D.n ℚ →ₗ[ℚ] complex_coordinate_condition E.n ℚ := (append_linear_map ℚ e).comp (LinearMap.id.prod α.mulVecLin)
theorem projection_mem_transfer (g : GradedFractionGenerators e U α G) {a : complex_coordinate_condition D.n ℚ} {b : complex_coordinate_condition D'.n ℚ} : bound_succ_of_transfer e a b ∈ G ↔ a ∈ U ∧ b = α *ᵥ a :=
  (g _).trans ⟨fun ⟨x, c, q⟩ => by
    obtain ⟨rfl, rfl⟩ := (pair_eq_pair_iff_1 a x b (α *ᵥ x)).1 q
    exact ⟨c, rfl⟩, fun ⟨c, q⟩ => ⟨a, c, by rw [q]; rfl⟩⟩
theorem mem_graph_residue_iff (g : GradedFractionGenerators e U α G) {a : complex_coordinate_condition D.n ℝ} {b : complex_coordinate_condition D'.n ℝ} : bound_succ_of_transfer e a b ∈ derivation_residue_set G ↔ a ∈ derivation_residue_set U ∧ b = exists_positive_trace_ratio α *ᵥ a := by
  simp only [L.mem_real_span_of_rational_duals, linear_map_transfer, projection_mem_transfer g, forall_and, ← linear_map_comp_rat_mul_vec]
  exact and_congr_right fun _ => ⟨eq_of_rat_linear_forms, fun q _ => by rw [q]⟩
theorem transfer_mem_iff (h : analytic_polynomial_principle e) {y a : complex_coordinate_condition D.n ℝ} {y₁ b : complex_coordinate_condition D'.n ℝ} : bound_succ_of_transfer e a b ∈ E.pp (bound_succ_of_transfer e y y₁) ↔ a ∈ D.pp y ∧ b ∈ D'.pp y₁ := by
  constructor
  · rintro ⟨z, q⟩
    obtain ⟨u, v, rfl⟩ := exists_split_fin_vector e z
    rw [mulVecLin_apply, ad_pair_apply h, pair_eq_pair_iff_1] at q
    exact ⟨⟨u, q.1⟩, v, q.2⟩
  · rintro ⟨⟨u, rfl⟩, v, rfl⟩
    exact ⟨bound_succ_of_transfer e u v, ad_pair_apply h _ _ _ _⟩
theorem exists_bracket_preserving_subspace (h : analytic_polynomial_principle e) (g : GradedFractionGenerators e U α G) {y : complex_coordinate_condition D.n ℝ} {y₁ : complex_coordinate_condition D'.n ℝ} : E.lie_subspace_compatible G (bound_succ_of_transfer e y y₁) ↔ D.lie_subspace_compatible U y ∧ y₁ ∈ D'.X ∧
    ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
      ad D'.L ℝ y₁ *ᵥ cartier_operator_of_perfect_field (α *ᵥ x) = exists_positive_trace_ratio α *ᵥ (ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x) := by
  constructor
  · rintro ⟨a, b, c⟩
    have b' := fun x (u : x ∈ U) x' (u' : x' ∈ U) =>
      (projection_mem_transfer g).1 (ad_pair_apply h x x' _ _ ▸ b _ ((projection_mem_transfer g).2 ⟨u, rfl⟩) _ ((projection_mem_transfer g).2 ⟨u', rfl⟩))
    have c' : ∀ x ∈ U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U ∧ ad D'.L ℝ y₁ *ᵥ cartier_operator_of_perfect_field (α *ᵥ x) = exists_positive_trace_ratio α *ᵥ (ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x) := fun x u => by
      have := c _ ((projection_mem_transfer g).2 ⟨u, rfl⟩)
      rwa [transfer_complexification, ad_pair_apply h, mem_graph_residue_iff g] at this
    exact ⟨⟨((mem_product_domain_iff h _ _).1 a).1, fun x u x' u' => (b' x u x' u').1, fun x u => (c' x u).1⟩, ((mem_product_domain_iff h _ _).1 a).2,
      fun x u => ⟨fun x' u' => (b' x u x' u').2.symm, (c' x u).2⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨(mem_product_domain_iff h _ _).2 ⟨a.1, b⟩, fun z u z' u' => ?_, fun z u => ?_⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      obtain ⟨x', v', rfl⟩ := (g z').1 u'
      rw [field_realization_eq_coordinates, field_realization_eq_coordinates, ad_pair_apply h, projection_mem_transfer g]
      exact ⟨a.2.1 x v x' v', ((c x v).1 x' v').symm⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      rw [field_realization_eq_coordinates, transfer_complexification, ad_pair_apply h, mem_graph_residue_iff g]
      exact ⟨a.2.2 x v, (c x v).2⟩

theorem canonical_height_estimate : even_theta_number_field_differential_condition := by
  intro D D' E e h
  have transfer_invariant_valuation_predicate : ∀ U α, GradedFractionGenerators e U α (U.map (rational_coordinate_map_2 e α)) := fun U α z => ⟨fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩, fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩⟩
  let p : complex_coordinate_condition E.n ℚ →ₗ[ℚ] complex_coordinate_condition D.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inl i)
  let p' : complex_coordinate_condition E.n ℚ →ₗ[ℚ] complex_coordinate_condition D'.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inr i)
  have hp : ∀ a b, p (bound_succ_of_transfer e a b) = a := transfer_inl
  have hp' : ∀ a b, p' (bound_succ_of_transfer e a b) = b := transfer_inr
  refine ⟨fun U α => ⟨_, transfer_invariant_valuation_predicate U α⟩, fun G z => ?_, fun U α G g => ⟨?_, fun _ _ => mem_graph_residue_iff g, fun y y₁ => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (p.comp G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨w, a⟩ q => by
      obtain ⟨u, v, rfl⟩ := exists_split_fin_vector e w
      obtain rfl : u = 0 := (hp u v).symm.trans q
      obtain rfl : v = 0 := z v a
      exact Subtype.ext coordinate_pair_zero)
    have k : ∀ u v, bound_succ_of_transfer e u v ∈ G → LinearMap.toMatrix' (p'.comp (G.subtype.comp s)) *ᵥ u = v := fun u v a => by
      have := congrArg (fun w : G => p' w.1) (LinearMap.congr_fun hs ⟨_, a⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, hp', LinearMap.id_apply] at this
      rw [← toLin'_apply, toLin'_toMatrix']
      exact this
    refine ⟨G.map p, LinearMap.toMatrix' (p'.comp (G.subtype.comp s)), fun w => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨u, v, rfl⟩ := exists_split_fin_vector e w
      exact ⟨u, ⟨_, a, hp u v⟩, by rw [k u v a]; rfl⟩
    · rintro ⟨_, ⟨w', a, rfl⟩, rfl⟩
      obtain ⟨u, v, rfl⟩ := exists_split_fin_vector e w'
      rwa [hp, k u v a]
  · obtain rfl : G = U.map (rational_coordinate_map_2 e α) := Submodule.ext fun z => (g z).trans (transfer_invariant_valuation_predicate U α z).symm
    exact (Submodule.equivMapOfInjective _ (fun a b q => ((pair_eq_pair_iff_1 _ _ _ _).1 q).1) U).finrank_eq.symm
  rw [field_realization_eq_coordinates]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, b⟩ := (exists_bracket_preserving_subspace h g).1 t.1
    refine ⟨⟨a, fun V s l x u => ?_⟩, b⟩
    refine hp x (α *ᵥ x) ▸ t.2 (V.comap p) (fun z c z' c' => ?_) (fun z c => ?_) ((projection_mem_transfer g).2 ⟨u, rfl⟩)
    · obtain ⟨v, w, rfl⟩ := exists_split_fin_vector e z
      obtain ⟨v', w', rfl⟩ := exists_split_fin_vector e z'
      rw [Submodule.mem_comap, hp] at c c'
      rw [ad_pair_apply h, Submodule.mem_comap, hp]
      exact s v c v' c'
    · obtain ⟨v, w, rfl⟩ := exists_split_fin_vector e z
      refine L.mem_real_span_of_rational_duals.2 fun φ => ?_
      rw [linear_map_transfer, Submodule.mem_comap, hp]
      exact L.mem_real_span_of_rational_duals.1 (l ⟨((mem_graph_residue_iff g).1 c.1).1, ((transfer_mem_iff h).1 c.2).1⟩) φ
  · have galois_valuation_estimate := (exists_bracket_preserving_subspace h g).2 ⟨t.1.1, t.2⟩
    refine ⟨galois_valuation_estimate, fun V s l z u => ?_⟩
    obtain ⟨x, v, rfl⟩ := (g z).1 u
    refine (t.1.2 (U ⊓ V.comap (rational_coordinate_map_2 e α)) (fun a c a' c' => ⟨t.1.1.2.1 a c.1 a' c'.1, ?_⟩) (fun a c => ?_) v).2
    · have := s _ c.2 _ c'.2
      change ad E.L ℚ (bound_succ_of_transfer e a (α *ᵥ a)) *ᵥ bound_succ_of_transfer e a' (α *ᵥ a') ∈ V at this
      rwa [ad_pair_apply h, ← (t.2.2 a c.1).1 a' c'.1] at this
    · have k : ∀ b ∈ derivation_residue_set U, ad D'.L ℝ y₁ *ᵥ (exists_positive_trace_ratio α *ᵥ b) = exists_positive_trace_ratio α *ᵥ (ad D.L ℝ y *ᵥ b) := fun b d => by
        have := local_approximation_bound.ad_mul_vec_mem_2 galois_valuation_estimate ((mem_graph_residue_iff g).2 ⟨d, rfl⟩)
        rw [ad_pair_apply h, mem_graph_residue_iff g] at this
        exact this.2
      have m : bound_succ_of_transfer e a (exists_positive_trace_ratio α *ᵥ a) ∈ derivation_residue_set V := l ⟨(mem_graph_residue_iff g).2 ⟨c.1, rfl⟩, (transfer_mem_iff h).2 ⟨c.2, -(exists_positive_trace_ratio α *ᵥ (ad D.L ℝ y *ᵥ a)), by
        rw [mulVecLin_apply, mulVec_neg, k _ (local_approximation_bound.ad_mul_vec_mem_2 t.1.1 c.1), ad_sq_eq_neg t.1.1.1 c.2, mulVec_neg, neg_neg]⟩⟩
      refine L.mem_real_span_of_rational_duals.2 fun φ => ⟨L.mem_real_span_of_rational_duals.1 c.1 φ, ?_⟩
      have := L.mem_real_span_of_rational_duals.1 m φ
      rwa [linear_map_transfer, linear_map_comp_rat_mul_vec] at this

end finite_scale_index.fib_100.BoundedMatrixComparison
