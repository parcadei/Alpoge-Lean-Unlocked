import P.ExistsBoundedAnnihilatorOfAeval_M13361

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.B
open Matrix Module finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.L
variable {j : ℕ}

section
variable {K X Y V : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
def local_condition_of_not_dvd (N : Fin j → Submodule K V) (U : Submodule K V) : Submodule K (Fin j → V) where
  carrier := {a | ∀ i, a i ∈ N i ∧ ∀ k, a i - a k ∈ U}
  zero_mem' i := ⟨zero_mem _, fun _ => (sub_self (0 : V)).symm ▸ zero_mem _⟩
  add_mem' a b i := ⟨add_mem (a i).1 (b i).1, fun k => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem ((a i).2 k) ((b i).2 k)⟩
  smul_mem' c _ a i := ⟨(N i).smul_mem c (a i).1, fun k => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact U.smul_mem c ((a i).2 k)⟩
variable [FiniteDimensional K X]
theorem weighted_product_pos_and_bound (U : Submodule K X) (f : X →ₗ[K] Y) : finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype]
theorem finrank_map_le_of_projections [FiniteDimensional K V] (S : Submodule K X) (f : X →ₗ[K] Y) (π : Fin j → X →ₗ[K] V) (N : Fin j → Submodule K V)
    (h0 : ∀ a, (∀ i, π i a = 0) → f a = 0) (h : ∀ k, ∀ a ∈ S, π k a = 0 → ∀ i, π i a ∈ N i) :
    finrank K (S.map f) ≤ finrank K V + ∑ i, finrank K (N i) := by
  obtain ⟨p, hp⟩ : ∃ p : X →ₗ[K] V, ∀ a ∈ S, p a = 0 → ∀ i, π i a ∈ N i := by
    cases j
    exacts [⟨0, fun _ _ _ i => i.elim0⟩, ⟨π 0, h 0⟩]
  have e1 := weighted_product_pos_and_bound S f
  have e2 := weighted_product_pos_and_bound S p
  have spe_100 := weighted_product_pos_and_bound (S ⊓ LinearMap.ker p) (LinearMap.pi π)
  have finite_prime_condition_of_max_valuation_diff := (S.map p).finrank_le
  have integral_polynomial_hypothesis_of_aux_conditions := Submodule.finrank_mono (show S ⊓ LinearMap.ker p ⊓ LinearMap.ker (LinearMap.pi π) ≤ S ⊓ LinearMap.ker f from
    fun a u => ⟨u.1.1, h0 a (congrFun u.2)⟩)
  let ι : (∀ i, N i) →ₗ[K] (Fin j → V) := LinearMap.pi fun i => (N i).subtype ∘ₗ LinearMap.proj i
  have eval_zero_combination_eq_sq := (Submodule.finrank_mono (show (S ⊓ LinearMap.ker p).map (LinearMap.pi π) ≤ LinearMap.range ι by
    rintro _ ⟨a, u, rfl⟩
    exact ⟨fun i => ⟨_, hp a u.1 u.2 i⟩, rfl⟩)).trans ι.finrank_range_le
  rw [finrank_pi_fintype] at eval_zero_combination_eq_sq
  omega
end

variable {E F : IsHypersurfacePresentation} {q : (Fin j → complex_coordinate_condition E.n ℚ) →ₗ[ℚ] complex_coordinate_condition F.n ℚ} {t : (Fin j → complex_coordinate_condition E.n ℝ) →ₗ[ℝ] complex_coordinate_condition F.n ℝ} {y : Fin j → complex_coordinate_condition E.n ℝ}
theorem ad_apply_single {R : Type} [CommRing R] (y : Fin j → complex_coordinate_condition E.n R) (i : Fin j) (b : complex_coordinate_condition E.n R) :
    (fun k => ad E.L R (y k) *ᵥ (Pi.single i b : Fin j → _) k) = Pi.single i (ad E.L R (y i) *ᵥ b) := funext fun k => by
  rcases eq_or_ne k i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
theorem ad_mem_of_lie_compatible_1 {U : RootCorootAxioms E.n} {y : complex_coordinate_condition E.n ℝ} (h : E.lie_subspace_compatible U y) : ∀ a ∈ E.subobject_of_weighted_submodule y, ∀ u ∈ U, ad E.L ℚ a *ᵥ u ∈ U := by
  let N : RootCorootAxioms E.n :=
    { carrier := {x | ∀ u ∈ U, ad E.L ℚ x *ᵥ u ∈ U}
      add_mem' := fun a b u v => by rw [ad_add_3, add_mulVec]; exact add_mem (a u v) (b u v)
      zero_mem' := fun u _ => by rw [ad_zero_2, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a u v => by rw [ad_smul_of_comm_ring, smul_mulVec]; exact U.smul_mem c (a u v) }
  refine show E.subobject_of_weighted_submodule y ≤ N from sInf_le ⟨fun x a x' b u v => ?_, mem_real_span_of_rational_duals.2 fun φ u v => linear_map_ad_mul_vec φ y u ▸ mem_real_span_of_rational_duals.1 (h.2.2 u v) φ⟩
  rw [eq_sub_of_add_eq (exists_section_derivative_matrix x x' u).symm]
  exact sub_mem (a _ (b u v)) (b _ (a u v))
variable (q t) in
structure CompatibleLieEmbedding : Prop where
  inj : Function.Injective t
  normalized_inverse_data_of_eval : ∀ a b, ad F.L ℚ (q a) *ᵥ q b = q fun i => ad E.L ℚ (a i) *ᵥ b i
  exists_integral_commutator_expansion : ∀ a b, ad F.L ℝ (t a) *ᵥ t b = t fun i => ad E.L ℝ (a i) *ᵥ b i
  phi : ∀ (φ : ℝ →ₗ[ℚ] ℚ) a, φ ∘ t a = q fun i => φ ∘ a i
  cartier_operator_of_perfect_field : ∀ a, cartier_operator_of_perfect_field (q a) = t fun i => cartier_operator_of_perfect_field (a i)
variable (h : CompatibleLieEmbedding q t)
include h
theorem CompatibleLieEmbedding.exi_113 {U : RootCorootAxioms F.n} (o : F.lie_subspace_compatible U (t y)) {i} (m : y i ∈ E.X) :
    ∃ k, E.lie_subspace_compatible k (y i) ∧ ∀ w, w ∈ derivation_residue_set k ↔ t (Pi.single i w) ∈ derivation_residue_set U := by
  have e : ∀ w, w ∈ derivation_residue_set (U.comap (q ∘ₗ LinearMap.single ℚ (fun _ => complex_coordinate_condition E.n ℚ) i)) ↔ t (Pi.single i w) ∈ derivation_residue_set U := fun w => by
    rw [mem_real_span_of_rational_duals, mem_real_span_of_rational_duals]
    refine forall_congr' fun φ => ?_
    rw [h.phi, show (fun k => φ ∘ (Pi.single i w : Fin j → _) k) = Pi.single i (φ ∘ w) from
      funext (Pi.apply_single (fun _ (v : complex_coordinate_condition E.n ℝ) => φ ∘ v) (fun _ => funext fun _ => φ.map_zero) i w)]
    rfl
  refine ⟨_, ⟨m, fun a u b v => ?_, fun a u => (e _).2 ?_⟩, e⟩
  · have := o.2.1 (q (Pi.single i a)) u (q (Pi.single i b)) v
    rwa [h.normalized_inverse_data_of_eval, ad_apply_single, Pi.single_eq_same] at this
  · rw [← ad_apply_single, ← h.exists_integral_commutator_expansion]
    exact ad_mem_of_mem_derivation_residue o.2.2 _ ((e _).1 (rational_cast_mem_real_span u))
theorem CompatibleLieEmbedding.up {U : RootCorootAxioms E.n} (o : ∀ i, E.lie_subspace_compatible U (y i)) (d : ∀ i k, y i - y k ∈ derivation_residue_set U) (m : t y ∈ F.X) :
    F.sd (t y) ≤ E.n + ∑ i, E.dyadic_quadratic_valuation_bound (U ⊓ E.subobject_of_weighted_submodule (y i)) (y i) := by
  have a := fun i => small_range_sequence_of_det (o i).1
  have shifted_commutator_sandwich_eq_zero : F.subobject_of_weighted_submodule (t y) ≤ (local_condition_of_not_dvd (fun i => E.subobject_of_weighted_submodule (y i)) U).map q := sInf_le ⟨by
    rintro _ ⟨b, u, rfl⟩ _ ⟨c, v, rfl⟩
    refine ⟨_, fun i => ⟨(a i).2.1 _ (u i).1 _ (v i).1, fun k => ?_⟩, (h.normalized_inverse_data_of_eval b c).symm⟩
    have := sub_mem (ad_mem_of_lie_compatible_1 (o k) _ (u k).1 _ ((v i).2 k)) (ad_mem_of_lie_compatible_1 (o i) _ (v i).1 _ ((u i).2 k))
    rwa [ad_mul_vec_eq_neg_swap (c i), ad_sub_1, sub_mulVec, mulVec_sub, sub_neg_eq_add, add_comm, sub_add_sub_cancel] at this,
    mem_real_span_of_rational_duals.2 fun φ => ⟨_, fun i => ⟨mem_real_span_of_rational_duals.1 (a i).2.2 φ, fun k => by
      convert mem_real_span_of_rational_duals.1 (d i k) φ using 1
      exact funext fun _ => (φ.map_sub _ _).symm⟩, (h.phi φ y).symm⟩⟩
  have mul_106 : derivation_residue_set (F.subobject_of_weighted_submodule (t y)) ≤ (local_condition_of_not_dvd (fun i => derivation_residue_set (E.subobject_of_weighted_submodule (y i))) (derivation_residue_set U)).map t := mul_vec_mem_of_generators.2 fun z u => by
    obtain ⟨b, v, rfl⟩ := shifted_commutator_sandwich_eq_zero u
    refine ⟨_, fun i => ⟨rational_cast_mem_real_span (v i).1, fun k => ?_⟩, (h.cartier_operator_of_perfect_field b).symm⟩
    convert rational_cast_mem_real_span ((v i).2 k) using 1
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have := finrank_map_le_of_projections ((derivation_residue_set (F.subobject_of_weighted_submodule (t y)) ⊓ F.pp (t y)).comap t) t (fun i => LinearMap.proj i)
    (fun i => derivation_residue_set (U ⊓ E.subobject_of_weighted_submodule (y i)) ⊓ E.pp (y i)) (fun b u => (congrArg t (funext u)).trans t.map_zero) fun k b u z i => by
      obtain ⟨c, v, e⟩ := mul_106 u.1
      obtain rfl := h.inj e
      have s := ad_sq_eq_neg m u.2
      rw [h.exists_integral_commutator_expansion, h.exists_integral_commutator_expansion, ← map_neg] at s
      refine ⟨derivation_residue_inf.ge ⟨?_, (v i).1⟩, -(ad E.L ℝ (y i) *ᵥ c i), ?_⟩
      · have w := (v i).2 k
        rwa [show c k = 0 from z, sub_zero] at w
      · rw [mulVecLin_apply, mulVec_neg]
        exact neg_eq_iff_eq_neg.2 (congrFun (h.inj s) i)
  rw [Submodule.map_comap_eq_of_le (inf_le_left.trans (mul_106.trans (LinearMap.map_le_range))), finrank_fin_fun,
    finrank_residue_inf_plane (lie_compatible_of_small_range (small_range_sequence_of_det m)), Finset.sum_congr rfl fun i _ => finrank_residue_inf_plane (lie_subspace_compatible_inf (o i) (lie_compatible_of_small_range (a i))), ← Finset.mul_sum] at this
  rw [IsHypersurfacePresentation.sd]
  omega
omit h
open PeriodDomainRepresentation in
theorem image_kernel_submodule_le {g r : ℕ} {B : PeriodDomainRepresentation g} (a : EmbeddingWeightHypotheses) (d : form_zero_locus_characterization) (y : LieHeightHypotheses) {l : B.L r} {x : B.P r} {𝔲} (s : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (h : lie_subspace_compatible l x) :
    B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed l ⊓ B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x)) (B.image_kernel_factorizations x) ≤ B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed (l ⊓ witt_lie_lift 𝔲 x)) (B.image_kernel_factorizations x) := by
  have m : lie_subspace_compatible (witt_lie_lift 𝔲 x) x := ⟨(witt_lift_sequence a s h.1.1).exists_spanning_field_generators a.l, lie_compatible_of_small_range (small_range_sequence_of_det h.2.1)⟩
  obtain ⟨n, e⟩ := analytic_set_eq_inter a h m
  obtain ⟨g1, g2, -⟩ := exists_kernel_factorization_preimage a d n
  refine ((y.polynomial_continuity_2 _ _ _ (lie_subspace_compatible_inf (exists_kernel_factorization_preimage a d h).1 m.2)).2.1 _ g1 fun v u => ?_).1
  obtain ⟨v, v', rfl⟩ := exists_frame_coordinates B.e v
  have w := ((B.prod_map_permuted_ratio.2.1 _ _).1 u.1).1
  obtain ⟨T, rfl, k⟩ := mem_analytic_sequence_of_period_eq a d h.1.1 w
  have c := (finite_witnesses_inl B.prod_map_permuted_ratio).subobject_of_weighted_submodule (y := B.image_kernel_factorizations x) (lie_filtration_coordinate (x := x) ▸ indexed_comap_inf_mem h.1.1)
  rw [lie_filtration_coordinate, ← orthogonal_splitting_projection_mem a d s h.1.1] at c
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := derivation_residue_inf.le u.2
  have tez_100 := mem_pullback_iff_comp.1 (derivation_residue_inf.le u1).2
  have twm_100 := mem_pullback_iff_comp.1 (derivation_residue_set_le_iff.2 c mem_subfield_of_algebraic_sequence)
  rw [Pi.sub_comp, lie_filtration_coordinate, block_projection_1] at tez_100 twm_100
  exact g2 (T, v') (e.ge ⟨⟨k _ h.1 ⟨w, tez_100⟩, u.1, (derivation_residue_inf.le u1).1⟩, k _ m.1 ⟨w, twm_100⟩, u.1, mem_subfield_of_algebraic_sequence⟩)
end ArithmeticAlgebra.B
