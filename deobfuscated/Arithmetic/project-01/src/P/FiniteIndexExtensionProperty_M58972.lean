import P.SeparatedBasisData_M52151
import P.MatrixFinsetProperty_M52463

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix finite_place_sum finite_place_sum.ControlledFiberMap ComplexTorusAction exponential_integrability_flag_lifting exponential_integrability_flag_lifting.exists_split_polarized_torus_embedding

namespace NumberFieldExtension_4

section
open int_106 PairedCoreHypotheses DualLieFrames.T Module
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem exists_adjoint_linear_combination {L : AddSubgroup (auxiliary_index_type n)} (h : L ≤ is_dependent_over_set.NondegenerateAdjointRepresentation n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, m • a ∈ L) : ∃ T l, IsSymplecticLatticeComparison L T l ∧
      (∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, ∑ j, c j • proj_comp_smul_add j (T a) ∈ L) ∧
      ∀ (j : Fin 8) (x : auxiliary_index_type n), T.symm (inj (m := fun _ : Fin 8 => n) j x) ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → x ∈ L := by
  classical
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_scaled_orthogonal_matrix m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : auxiliary_index_type (algebraic_valuation_subring n) →ₗ[ℚ] Fin 4 → auxiliary_index_type n := LinearMap.pi fun i => proj_comp_smul_add (σ (.inl i))
  let q : auxiliary_index_type (algebraic_valuation_subring n) →ₗ[ℚ] Fin 4 → auxiliary_index_type n := LinearMap.pi fun i => proj_comp_smul_add (σ (.inr i))
  have all : ∀ {P : auxiliary_index_type n → Prop} {a : auxiliary_index_type (algebraic_valuation_subring n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (proj_comp_smul_add i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have exists_injective_matrix_extension : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨flat_bound_of_surjective_tests fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, auxiliary_polynomial_substitution_1 a b = four_tuple_pairing (p a) (p b) + four_tuple_pairing (q a) (q b) := fun a b => by
    rw [pairing_eq_sum_projections, ← σ.sum_comp, Fintype.sum_sum_type, four_tuple_pairing_eq_sum, four_tuple_pairing_eq_sum]
    rfl
  let r := q - four_matrix_action A ∘ₗ p
  let L' : AddSubgroup (auxiliary_index_type (algebraic_valuation_subring n)) :=
    { carrier := {a | (∀ i, p a i ∈ coordinate_subgroup L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ coordinate_subgroup L := fun a p b q => exists_integer_pairing (h p) (h q)
  have low : ∀ a, (∀ i, proj_comp_smul_add i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (four_matrix_action_mem A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • proj_comp_smul_add i a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n := fun a x =>
    all (P := fun y => m • y ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n) (fun i => multiple_mem_adjoint_representation k (x.1 i)) fun i => multiple_mem_adjoint_representation k (by
      have := add_mem (le (x.2 i)) (four_matrix_action_mem A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : SelfDualLatticeConditions (M := ⊥) 1 m L' := ⟨m0, fun a => (orthogonal_matrix_coordinate_criterion h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := exists_injective_matrix_extension u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => nondegenerate_projection.2 fun i => map_nsmul (proj_comp_smul_add i) m a ▸ up a x i, fun g a a' x y => by
      have := nondegenerate_projection.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (proj_comp_smul_add i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : Equ_100) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ Alg_100)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_integer_basis_of_coeff_bound
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (proj_comp_smul_add i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    ⟨σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩,
    fun j x hx => ?_⟩
  rotate_left
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - four_matrix_action A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, four_matrix_action_apply]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  · have hL' : inj (m := fun _ : Fin 8 => n) j x ∈ L' := by
      simpa only [T.apply_symm_apply] using (t₂ _).2 hx
    obtain ⟨i | i, rfl⟩ := σ.surjective j
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = Pi.single i x := by
        funext i'
        simp [p, projection_injection_single, Pi.single_apply]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = 0 := by
        funext i'
        simp [q, projection_injection_single]
      have hx : x ∈ coordinate_subgroup L := by simpa [hp] using hL'.1 i
      have hA (i') : A i' i • x ∈ L := by
        have := hL'.2 i'
        simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, hp, hq] at this
        rw [Pi.sub_apply, four_matrix_action_apply] at this
        simpa [Pi.single_apply, -zsmul_eq_mul] using this
      have hs : s • x ∈ L := by
        have hs : s = ∑ i', A i' i * A i' i := by
          simpa [Matrix.mul_apply] using (congrFun (congrFun a₂ i) i).symm
        rw [hs, Finset.sum_smul]
        exact sum_mem fun i' _ => by rw [mul_smul]; exact zsmul_mem (hA i') _
      have hm : (m * m) • x ∈ L := by
        rw [mul_smul]
        exact k _ (multiple_mem_adjoint_representation k hx)
      have one : ((m * m : ℕ) : ℤ) - s = 1 := by push_cast; linarith
      have hm' : ((m * m : ℕ) : ℤ) • x ∈ L := by rw [natCast_zsmul]; exact hm
      have := sub_mem hm' hs
      rwa [← sub_smul, one, one_smul] at this
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = 0 := by
        funext i'
        simp [p, projection_injection_single]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = Pi.single i x := by
        funext i'
        simp [q, projection_injection_single, Pi.single_apply]
      have := hL'.2 i
      simpa [r, hp, hq] using this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - four_matrix_action A _ i = y (_ - four_matrix_action A _ i)
  rw [map_sub, four_matrix_action_apply, four_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

end

end NumberFieldExtension_4

open NumberFieldExtension_4 in
theorem finite_index_extension_property : geometric_height_condition := by
  intro g k Γ X
  obtain ⟨T, l, z, ⟨i₀, d, d₁, retract⟩, reflect⟩ := exists_adjoint_linear_combination X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ algebraic_valuation_subring (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := adjoint_approximation_block_diagonal fun _ : Fin 8 => X.exi_130
  obtain ⟨W, w, lin⟩ : ∃ W, Adj_101 W ∧ period_matrix_compatibility W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := scale_estimate_transform block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (chain_of_injective_reindexing a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (exists_period_complex_structure w) (exists_period_complex_structure block)
  have back : period_matrix_compatibility _ W T.symm.toLinearMap := (s'.polynomial_expression_bound_map_of_monomials s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.polynomial_expression_bound_map_of_monomials s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (proj_comp_smul_add i ∘ₗ T.toLinearMap) ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm
  let ψ (i : Fin 8) := aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (aeval_eq_zero_iff_of_prime_relation q (T.symm a)) = proj_comp_smul_add i a :=
    congrArg (proj_comp_smul_add i) ((congrArg T (index_equiv_apply_symm q.symm _)).trans (T.apply_symm_apply a))
  have slice_intersection_dimension_bound (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ NondegenerateAdjointRepresentation _ := by
    simpa only [index_equiv_apply_symm] using map_mem_integral_lattice q (z.low (aeval_eq_zero_iff_of_prime_relation q.symm a) o)
  have isometry (a b) : ∑ i, auxiliary_polynomial_substitution_1 (φ i a) (φ i b) = auxiliary_polynomial_substitution_1 a b :=
    ((pairing_eq_sum_projections _ _).symm.trans (z.sp _ _)).trans (auxiliary_substitution_eq q.symm a b)
  have reindex : period_matrix_compatibility (W.submatrix q q) W (aeval_eq_zero_iff_of_prime_relation q.symm) := by simpa using period_compatibility_reindex q.symm (W.submatrix q q)
  have down (i) : period_matrix_compatibility _ _ (φ i) := matrix_compatibility_comp reindex (matrix_compatibility_comp lin (block_diagonal_projection_compatible i))
  have up (i) : period_matrix_compatibility _ _ (ψ i) := matrix_compatibility_comp (matrix_compatibility_comp (block_diagonal_compatibility_1 (W := fun _ : Fin 8 => X.Ω) i) back) (period_compatibility_reindex q W)
  have sum (a) : ∑ i, ψ i (φ i a) = a := by
    have glue : ∑ i, inj (m := fun _ : Fin 8 => Fin g) i (proj_comp_smul_add i (T (aeval_eq_zero_iff_of_prime_relation q.symm a))) = T (aeval_eq_zero_iff_of_prime_relation q.symm a) := by
      refine Prod.ext (funext fun ⟨j, x⟩ => ?_) (funext fun ⟨j, x⟩ => ?_) <;>
        simp [inj, flat_bound_of_surjective_tests, proj_comp_smul_add, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply,
          LinearMap.funLeft_apply]
    change ∑ i, aeval_eq_zero_iff_of_prime_relation q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i (proj_comp_smul_add i (T (aeval_eq_zero_iff_of_prime_relation q.symm a))))) = a
    rw [← map_sum, ← map_sum, glue, T.symm_apply_apply, index_equiv_apply_symm]
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : auxiliary_index_type (Fin g) ⧸ X.lattice) = (φ i a' : auxiliary_index_type (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (flat_bound_of_surjective_tests x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := exists_equivariant_lift_preserving_subgroup X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (NondegenerateAdjointRepresentation _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := exists_action_representative X z σ (map_mem_integral_lattice q.symm o)
      refine ⟨aeval_eq_zero_iff_of_prime_relation q a', map_mem_integral_lattice q m, fun i => (h i).trans ?_⟩
      change _ = ((proj_comp_smul_add i (T (aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q a'))) : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice)
      rw [show aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q a') = a' from index_equiv_apply_symm q.symm a']
  have h_loc_23683 (σ) (a a' : auxiliary_index_type (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : auxiliary_index_type (Fin g)) = (l • φ i a' : auxiliary_index_type (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (map_mem_integral_lattice q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.torus_approximation_of_linear_maps (orbit_approximation_submatrix q w) down isometry z.ne (fun a o i => z.up _ (map_mem_integral_lattice q.symm o) i) σ
    (u := Φ σ) (h_loc_23683 σ)
  let Y : ComplexTorusAction (8 * g) 1 Γ := ⟨W.submatrix q q, NondegenerateAdjointRepresentation _, Φ, orbit_approximation_submatrix q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  choose N height_degree_bound_3 hN using fun i : Fin 8 => exists_continuous_linear_reindexing X.exi_130 (orbit_approximation_submatrix q w) up (Pi.single i 1)
  choose P _ hP using fun i : Fin 8 => exists_continuous_linear_reindexing (orbit_approximation_submatrix q w) X.exi_130 down (Pi.single i 1)
  obtain ⟨Q, rho_sq_eq, hQ⟩ := exists_continuous_linear_reindexing (orbit_approximation_submatrix q w) X.exi_130 down d
  have hN' (i a) : N i (chain_of_injective_reindexing a) = chain_of_injective_reindexing (ψ i a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hP' (i a) : P i (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φ i a) := by
    rw [hP]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (chain_of_injective_reindexing a) = chain_of_injective_reindexing ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' (i : Fin 8) : Hom X Y := ⟨ψ i, (N i).toLinearMap, hN' i, (height_degree_bound_3 i).1, fun a o => low _ fun j => by
    rw [slice_intersection_dimension_bound]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun j => by
      change X.action σ (φ j (ψ i a) : auxiliary_index_type (Fin g) ⧸ X.lattice) = (φ j (ψ i a') : auxiliary_index_type (Fin g) ⧸ X.lattice)
      rw [slice_intersection_dimension_bound, slice_intersection_dimension_bound]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', rho_sq_eq.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (map_mem_integral_lattice q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (map_mem_integral_lattice q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : auxiliary_index_type (Fin (8 * g))) : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : auxiliary_index_type (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, i₀, fun i => ⟨fun x y => ?_, fun a o => ?_⟩, ⟨d, d₁, fun i x => ?_⟩, fun b => ?_, fun b => ?_⟩
  · refine dense_range_reindexing.induction_on₂ (p := fun x y => sym (N i x) (N i y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', substitution_reindex, substitution_reindex, ← isometry]
    simp [slice_intersection_dimension_bound, apply_ite, ite_apply, auxiliary_substitution_eq_1]
  · have m := map_mem_integral_lattice q.symm o
    change aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i a))) ∈ _ at m
    exact reflect i a (by rwa [show aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q _) = _ from index_equiv_apply_symm q.symm _] at m)
  · refine dense_range_reindexing.induction_on (p := fun x => Q (N i x) = d i • x) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hN', hQ']
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, slice_intersection_dimension_bound, smul_ite, smul_zero]
    ext <;> simp [chain_of_injective_reindexing]
  · exact ⟨fun i => φ i b, (sum b).symm⟩
  · refine ⟨fun i => P i b, dense_range_reindexing.induction_on (p := fun x => x = ∑ i, N i (P i x)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
    simp only [hP', hN']
    conv_lhs => rw [← sum a]
    ext <;> simp [chain_of_injective_reindexing, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

end NumberFieldEmbeddings_1.RelativeForm_1
