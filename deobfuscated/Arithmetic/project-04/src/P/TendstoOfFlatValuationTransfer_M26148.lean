import P.GOfLefschetzAndSymmetricOperators_M27906
import P.ContDiffAtComplexLinearApply_M90400

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationTower_1.V
open IntermediateField GT ValuedFieldExtensions_6 Set UniformBounds_1 UniformBounds_1.ValuationRestriction_4
open UniformPoints_1.W (AdicFiberLiftingHypotheses has_normalized_inverse_data)
open Fintype (card)
theorem matrix_bound_of_compatible_representation {τ : Type} [Fintype τ] (p : ℕ → Set τ → Prop) (h : ∀ i, p i ∅) : ∃ i ≤ card τ, ∃ A, p (i + 1) A ∧ ∀ a ∉ A, ¬ p i (insert a A) := by
  by_contra! q
  have : ∀ j ≤ card τ + 1, ∃ A : Set τ, A.ncard = j ∧ p (card τ + 1 - j) A := fun j l => by
    induction j with
    | zero => exact ⟨∅, ncard_empty _, h _⟩
    | succ j ih =>
      obtain ⟨A, e, a⟩ := ih (by omega)
      obtain ⟨b, n, c⟩ := q (card τ - j) (by omega) A (by rwa [show card τ - j + 1 = card τ + 1 - j by omega])
      exact ⟨_, by rw [ncard_insert_of_notMem n, e], by rwa [Nat.add_sub_add_right]⟩
  obtain ⟨A, e, -⟩ := this _ le_rfl
  have := ncard_le_card A
  rw [Nat.card_eq_fintype_card] at this
  omega
def mem_succ_of_bounded_iteration (C : ℕ → ℕ) (m c N : ℕ) : ℕ := ((C N + 1) * m + m + (c * (C N + 1) + c)) * N
theorem le_iteration_bound (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N : ℕ) : N ≤ mem_succ_of_bounded_iteration C m c N := Nat.le_mul_of_pos_left _ (by omega)
theorem le_iterate_bounded_step (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N i : ℕ) : N ≤ (mem_succ_of_bounded_iteration C m c)^[i] N := Function.id_le_iterate_of_id_le (le_iteration_bound C h c) i N
theorem exists_uniform_lattice_bound_1 {P D V : ℕ → ℕ} (hP : ∀ s, P s ≤ AdicFiberLiftingHypotheses 6 (100 ^ 1) s) (hD : ∀ s, D s ≤ AdicFiberLiftingHypotheses 6 (100 ^ 1) s) (hV : ∀ s, V s ≤ AdicFiberLiftingHypotheses 6 (100 ^ 1) s) {s q d m r i : ℕ} (h : q + d ≤ s) (m0 : 0 < m) (hm : m ≤ 2 ^ 2 ^ (d + 14))
    (hr : r ≤ D (s + m)) (hi : i ≤ q) : (mem_succ_of_bounded_iteration (fun N => V (P (N * N) + P (N * N) * D (P (N * N) + N))) m ((s + q + 1) * m))^[i + 1] (s + m + (s + q + 1) * m + r + 4) * r ≤ AdicFiberLiftingHypotheses 6 (100 ^ 3 * (s + 1)) s := by
  have a1 : has_normalized_inverse_data 6 4 s m := hm.trans (has_normalized_inverse_data.pow has_normalized_inverse_data.exists_exponential_counting_parameters (has_normalized_inverse_data.pow has_normalized_inverse_data.exists_exponential_counting_parameters (has_normalized_inverse_data.add has_normalized_inverse_data.measure_singleton_eq_zero has_normalized_inverse_data.exists_exponential_counting_parameters)))
  have a2 : has_normalized_inverse_data 6 5 s (s + m) := has_normalized_inverse_data.add has_normalized_inverse_data.measure_singleton_eq_zero a1
  have a3 : has_normalized_inverse_data 6 107 s (s + m + (s + q + 1) * m + r + 4) := has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.add (has_normalized_inverse_data.add a2 (has_normalized_inverse_data.mul (has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.add has_normalized_inverse_data.measure_singleton_eq_zero has_normalized_inverse_data.measure_singleton_eq_zero)) a1)).mono (hr.trans (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hD _) a2)))
  generalize (s + q + 1) * m = c at a3 ⊢
  generalize e : mem_succ_of_bounded_iteration _ m c = f
  have le_one_sub_inv_mul := fun i => e ▸ le_iterate_bounded_step _ m0 c (s + m + c + r + 4) i
  have iterate_two_pow_le_ack := has_normalized_inverse_data.cont_diff_at_complex_linear_apply (has_normalized_inverse_data.circle_phase_recursion (k := 6) (j := 400) (fun i => f^[i] (s + m + c + r + 4)) (fun i => by
    have := le_one_sub_inv_mul i
    rw [Function.iterate_succ_apply']
    generalize f^[i] _ = N at this ⊢
    have evr_100 : has_normalized_inverse_data 6 101 N (P (N * N)) := has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hP _) (has_normalized_inverse_data.mul (j := 0) has_normalized_inverse_data.measure_singleton_eq_zero has_normalized_inverse_data.measure_singleton_eq_zero)
    have blm_100 : has_normalized_inverse_data 6 202 N (D (P (N * N) + N)) := has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hD _) (has_normalized_inverse_data.add evr_100 has_normalized_inverse_data.measure_singleton_eq_zero)
    have def_100 : has_normalized_inverse_data 6 305 N (V (P (N * N) + P (N * N) * D (P (N * N) + N)) + 1) := has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hV _) (has_normalized_inverse_data.add (j := 203) evr_100.mono (has_normalized_inverse_data.mul evr_100.mono blm_100)))
    exact e ▸ (has_normalized_inverse_data.mul (has_normalized_inverse_data.add (has_normalized_inverse_data.add (has_normalized_inverse_data.mul def_100 has_normalized_inverse_data.measure_singleton_eq_zero) has_normalized_inverse_data.measure_singleton_eq_zero) (has_normalized_inverse_data.add (has_normalized_inverse_data.mul has_normalized_inverse_data.measure_singleton_eq_zero def_100) has_normalized_inverse_data.measure_singleton_eq_zero)) has_normalized_inverse_data.measure_singleton_eq_zero).mono) (i + 1)) a3
  exact (has_normalized_inverse_data.mul iterate_two_pow_le_ack (le_trans (by have := le_one_sub_inv_mul (i + 1); omega) iterate_two_pow_le_ack)).mono (by omega)
section
variable {F B L σ ι : Type} [Field F] [Field B] [Field L] [Algebra F B]
theorem exi_111 {U : Submodule F B} (f : U.FG) {r : ℕ} {ψ : Fin r → B} (li : LinearIndependent F ψ) (h : ∀ i, ψ i ∈ U) : r ≤ Module.finrank F U := by
  have := Module.Finite.iff_fg.2 f
  simpa using (LinearIndependent.of_comp U.subtype (v := fun i => (⟨ψ i, h i⟩ : U)) li).fintype_card_le_finrank
theorem cont_diff_and_polynomial_of_linear_generators {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {p : MvPolynomial σ F} {C : ℕ} (d : p.totalDegree ≤ C) : MvPolynomial.aeval u p ∈ U ^ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun α a => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (pow_le_pow_right' (Submodule.one_le.2 h1) ((MvPolynomial.le_totalDegree a).trans d) ?_)
  rw [Finsupp.sum]
  induction α.support using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (h i) _) ih
theorem valuation_nat_eq_one_of_comap_eq (α : B →+* L) (O : ValuationSubring L) {a b : B} (h : (O.comap α).valuation a ≤ (O.comap α).valuation b) : O.valuation (α a) ≤ O.valuation (α b) :=
  let ⟨c, e⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h; (O.valuation_le_iff _ _).2 ⟨⟨α c, c.2⟩, (map_mul α _ _).symm.trans (congrArg α e)⟩
theorem prime_degree_bounds_map_cast_int_matrix {K' : Type} [Field K'] [Algebra K' L] (β : F →+* K') (α : B →+* L) (h : ∀ a, algebraMap K' L (β a) = α (algebraMap F B a)) {θ : B} :
    (adjoin F {θ} = ⊤ → ∀ x, α x ∈ adjoin K' {α θ}) ∧ ∀ (O : ValuationSubring L) χ, SplitInvariantFrame (O.comap α) θ χ → SplitInvariantFrame O (α θ) (χ.map β) := by
  have ev : ∀ (p : Polynomial F) (x : B), α (Polynomial.aeval x p) = Polynomial.aeval (α x) (p.map β) := fun p x => Polynomial.map_aeval_eq_aeval_map (RingHom.ext h) p x
  refine ⟨fun e x => (adjoin_le_subfield F {θ} (K := (adjoin K' {α θ}).toSubfield.comap α) (range_subset_iff.2 fun c => ?_) (singleton_subset_iff.2 (mem_adjoin_simple_self _ _))) (e.ge trivial),
    fun O χ ⟨a, b, c, d⟩ => ⟨a.map β, by rw [← ev, b, map_zero], fun n => by rw [Polynomial.coeff_map, h]; exact c n, ?_⟩⟩
  · exact show α _ ∈ adjoin K' {α θ} from h c ▸ IntermediateField.algebraMap_mem _ _
  · rw [Polynomial.derivative_map, ← ev, ← O.valuation.map_one, ← α.map_one]
    exact le_antisymm (valuation_nat_eq_one_of_comap_eq α O (d.trans (map_one _).symm).le) (valuation_nat_eq_one_of_comap_eq α O (d.trans (map_one _).symm).ge)
variable (F) in
def matrix_reindex_condition [Fintype σ] [Fintype ι] (u : σ → B) (b : ι → B) (C : ℕ) : Prop := ∃ (p : MvPolynomial σ F) (θ φ : B) (χ : Polynomial (adjoin F (range u))), MvPolynomial.aeval u p ≠ 0 ∧ p.totalDegree ≤ C ∧
  adjoin (adjoin F (range u)) {θ} = ⊤ ∧ φ ≠ 0 ∧ ∀ O, Over F O → O.valuation φ * ht b O ≤ ht u O ^ C ∧ ((∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → SplitInvariantFrame O θ χ)
theorem valuation_derivation_estimate_1 {Λ P Q : Type} [Algebra F L] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ}
    (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) {f v : Λ ⊕ Fin (c * C + c) → L} (v0 : ∀ l, v l ≠ 0) (h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = f l * v l)
    {G : L} {h : O.ValueGroup} (g1 : EtaleSolution D O m G (h ^ c)) (g2 : ∀ q, EtaleSolution D O m (G * x q) (h ^ c)) (lift_compatibility_of_intertwining : ∀ π : _ → P, EtaleSolution D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ O.valuation (v (.inr l))) : EtaleSolution D O (C * m + m) (G ^ C * (∏ l, f l) * G) (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹ := by
  obtain ⟨u, hu, u0, map_partial_sum⟩ := exists_valuation_eq_height x O
  have h1 : EtaleSolution D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  choose f' hf' lie_generators_eq_smul using h2
  have h3 : EtaleSolution D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := pow_le_scaled_submodule (o := o) le_rfl C (eval_sum_elim_eq_algebra_map_mul α ρ G (valuation_subspace D m (h ^ c) F o) lift_compatibility_of_intertwining C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, map_partial_sum, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine valuation_aeval_le_pow ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero _).2 (v0 _))
    have := Finset.pow_card_le_prod Finset.univ (fun l => O.valuation (v (.inr l))) _ fun l _ => hb l
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => lie_generators_eq_smul l, cancel_inverse_product _ _ _ u0 v0] at h4
theorem tendsto_of_flat_valuation_transfer [Algebra F L] [Fintype σ] [Fintype ι] {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {b : ι → B} {C : ℕ} {f φ : B} (pair_eq_code_of_equality : f ≠ 0) (hf : f ∈ U ^ C) (base_change_morphism : φ ≠ 0)
    (α : B →ₐ[F] L) {O : ValuationSubring L} {w : Option σ → L} (e : ∀ a, w a = α (a.elim f⁻¹ u)) {b' : ι → L} (e' : ∀ i, α (b i) = b' i)
    (d : (O.comap (α : B →+* L)).valuation φ * ht b _ ≤ ht u _ ^ C) : (∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α f * v) ∧ O.valuation v = ht w O) ∧
      ∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α φ * v) ∧ ht b' O ≤ O.valuation v := by
  have m : ∀ a ∈ U ^ C, ∀ b ∈ U, a * b ∈ U ^ (C + 1) := fun a p b q => pow_succ U C ▸ Submodule.mul_mem_mul p q
  constructor
  · obtain ⟨v, wed_100, v0, ev⟩ := exists_valuation_eq_height w O
    refine ⟨v, v0, ?_, ev⟩
    rcases wed_100 with rfl | ⟨_ | a, rfl⟩
    · exact ⟨_, m _ hf _ h1, by rw [map_mul, map_one]⟩
    · exact ⟨_, Submodule.pow_mem_pow _ h1 _, by rw [e, ← map_mul, one_pow]; exact congrArg α (mul_inv_cancel₀ pair_eq_code_of_equality).symm⟩
    · exact ⟨_, m _ hf _ (h a), by rw [map_mul, e]; rfl⟩
  · obtain ⟨v, wed_100, v0, ev⟩ := exists_valuation_eq_height u (O.comap (α : B →+* L))
    have q : ∀ a, (O.comap (α : B →+* L)).valuation a ≤ ht b _ → O.valuation (α a) ≤ O.valuation (α (v ^ C / φ)) := fun a q => valuation_nat_eq_one_of_comap_eq (α : B →+* L) O (by
      rw [map_div₀, le_div_iff₀ ((Valuation.pos_iff _).2 base_change_morphism), map_pow, ev, mul_comm]
      exact (mul_le_mul' le_rfl q).trans d)
    refine ⟨α (v ^ C / φ), (map_ne_zero α).2 (div_ne_zero (pow_ne_zero _ v0) base_change_morphism), ⟨_, m _ (Submodule.pow_mem_pow _ (show v ∈ U from ?_) _) _ h1, by rw [← map_mul, mul_div_cancel₀ _ base_change_morphism, mul_one]⟩,
      pointed_extension_bound (by simpa using q 1 ((map_one _).trans_le (one_le_height _ _))) fun i => e' i ▸ q _ (log_height_le_of_comparison _ _ i)⟩
    rcases wed_100 with rfl | ⟨a, rfl⟩
    exacts [h1, h a]
end
set_option maxHeartbeats 400000 in
theorem prime_specialization_of_uniformizer (hP : differential_span_height_comparison) (hD : scalar_extension_hypothesis) (hC : prime_power_valuation_comparison) {F Ω R B σ₀ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Fintype σ₀] (definable_relation_of_terms : extension_valuation_condition Ω R) (ge : GeometricReductionHypotheses Ω R) {r : ℕ} {ψ : Fin r → R} (bi : embedding_family_condition_1 Ω ψ)
    {m l s C : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : DerivationEmbeddingFamily j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) {u : σ₀ → B}
    (hu : ∀ i, ∃ π : Equiv.Perm _, exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j = u i) (bilinear_operation_bound : matrix_reindex_condition F u (algebraMap Ω B ∘ b) C) :
    embedding_family_condition F Ω R (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → OrthogonalTripotentDecomposition z D → (∀ π : Equiv.Perm _, PairedRepresentationBounds D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • exists_integral_commutator_expansion ψ (ι ∘ π))) → GeneralType_1 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  intro L _ _ _ _ ι h_loc_9164 σ _ _ z D g symmetric_shear_conjugation exists_valuation_comparison_family hg
  obtain ⟨eventually_eq_of_equal_invariants, -⟩ := hC F Ω R definable_relation_of_terms ge r ψ bi _ B j pj
  obtain ⟨p, θ, φ, χ, pair_eq_code_of_equality, dp, h_loc_6218, base_change_morphism, bilinear_operation_bound⟩ := bilinear_operation_bound
  have h1 : (1 : B) ∈ Submodule.span F (range fun π : Equiv.Perm (Fin s × Fin r) => exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j) := Submodule.subset_span ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self eventually_eq_of_equal_invariants]⟩
  have h2 := fun i => Submodule.subset_span (R := F) (mem_range.2 (hu i))
  have le : adjoin F (range u) ≤ Φ F ψ j := adjoin.mono _ _ _ (range_subset_iff.2 hu)
  have pos : 0 < (C + 1) * m + m := Nat.add_pos_right _ hm
  obtain ⟨exi_122, -⟩ := hC F Ω R definable_relation_of_terms ge r ψ bi _ L ι h_loc_9164
  choose α β hα cα hβ using exists_map_of_embedding_families (F := F) hP hC definable_relation_of_terms ge bi pj h_loc_9164
  have im := fun l => prime_degree_bounds_map_cast_int_matrix ((β l).comp (IntermediateField.inclusion le).toRingHom) (α l : B →+* L) (fun a => hβ l (IntermediateField.inclusion le a)) (θ := θ)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC definable_relation_of_terms ge bi hs h_loc_9164 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp ((im l).1 h_loc_6218 (j i a))
  have exists_invariant_of_bounded_degree : ∀ l {O}, Over F O → Over F (O.comap (α l : B →+* L)) := fun l O o a => show α l _ ∈ O from (α l).commutes a ▸ o a
  have a0 : IsIntegral (Φ F ψ ι) ((α (.inl ⟨0, pos⟩) : B →+* L) θ) := (al.isAlgebraic θ).isIntegral.map_of_comp_eq (β _) _ (RingHom.ext (hβ _))
  have weighted_ring_hom := algebraic_of_monic_generator (top _) (minpoly.monic a0) (minpoly.aeval _ _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι :=
    ⟨fun π => ⟨exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have matrix_lattice_of_coprime_level : adjoin F (range x) = ⊤ := adjoin_range_eq_top_of_subset (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  obtain ⟨w, hw⟩ : ∃ w : Option σ₀ → Φ F ψ j, ∀ a, algebraMap _ B (w a) = a.elim (MvPolynomial.aeval u p)⁻¹ u := ⟨fun a => a.elim
    ⟨_, le (inv_mem (algebra_adjoin_le_adjoin F _ ((Algebra.adjoin_range_eq_range_aeval F u).ge ⟨p, rfl⟩)))⟩ fun i => ⟨_, le (subset_adjoin _ _ ⟨i, rfl⟩)⟩, fun a => by cases a <;> rfl⟩
  have weighted_idempotent_presentation : ∀ l a, algebraMap _ L (β l (w a)) = α l (a.elim (MvPolynomial.aeval u p)⁻¹ u) := fun l a => (hβ l _).trans (congrArg (α l) (hw a))
  have period_function_space : g • exists_integral_commutator_expansion ψ ι ≠ 0 := smul_ne_zero symmetric_shear_conjugation exi_122
  have extend_with_witnesses : (g • exists_integral_commutator_expansion ψ ι) ^ (C + 1) * (∏ l, α l (l.elim (fun _ => MvPolynomial.aeval u p) fun _ => φ)) * (g • exists_integral_commutator_expansion ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ period_function_space) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 (by cases l; exacts [pair_eq_code_of_equality, base_change_morphism]))) period_function_space
  refine ⟨hD F (Φ F ψ ι) L σ _ _ z D x _ (fun l a => β (.inl l) (w a)) _ exists_valuation_comparison_family (is_algebraic_of_adjoin_eq_top matrix_lattice_of_coprime_level) weighted_ring_hom pos extend_with_witnesses (fun l => ⟨_, _, top _, fun O o h => (im (.inl l)).2 O χ ?_⟩) fun O o => ?_, weighted_ring_hom⟩
  · have h : ∀ a : Option σ₀, a.elim (MvPolynomial.aeval u p)⁻¹ u ∈ O.comap (α (.inl l) : B →+* L) := fun a => show α _ _ ∈ O from weighted_idempotent_presentation _ a ▸ h a
    have o := exists_invariant_of_bounded_degree (.inl l) o
    generalize O.comap (α (.inl l) : B →+* L) = O at h o ⊢
    refine (bilinear_operation_bound O o).2 (fun i => h (some i)) (le_antisymm ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (fun _ _ => o _) fun i => h (some i))) ?_)
    have := (O.valuation_le_one_iff _).2 (h none)
    rwa [Option.elim, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 pair_eq_code_of_equality)] at this
  have h0 : ∀ π : Equiv.Perm _, EtaleSolution D O m (g • exists_integral_commutator_expansion ψ ι * (exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ exi_122]
    exact hg π O o
  have h3 : EtaleSolution D O m (g • exists_integral_commutator_expansion ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  have q := fun l => tendsto_of_flat_valuation_transfer h1 h2 pair_eq_code_of_equality (cont_diff_and_polynomial_of_linear_generators h1 h2 dp) base_change_morphism (α l) (w := algebraMap _ L ∘ fun a => β l (w a)) (weighted_idempotent_presentation l) (b' := algebraMap Ω L ∘ b) (fun i => cα l (b i)) (bilinear_operation_bound _ (exists_invariant_of_bounded_degree l o.2)).1
  choose v v0 v1 v2 using fun l => (q (.inl l)).1
  choose v' wei_121 tez_100 twm_100 using fun l => (q (.inr l)).2
  simp only [← v2]
  exact valuation_derivation_estimate_1 o.2 α _ (algebraMap _ L ∘ x) (v := Sum.elim v v') (Sum.forall.2 ⟨v0, wei_121⟩) (Sum.forall.2 ⟨v1, tez_100⟩) h3
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prod_map_permuted_ratio α hα π]; exact h0 _) twm_100
theorem fin (hF : dehomogenization_coeff_spec_1) (hR : siegel_family_number_field_valuation_condition) (hP : differential_span_height_comparison) (hD : scalar_extension_hypothesis) (hN : general_type_descent_of_valuation) (hC : prime_power_valuation_comparison) {k Ω R τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} (h_loc_11233 : extension_valuation_condition k Ω) (tb : IsTranscendenceBasis k t) (definable_relation_of_terms : extension_valuation_condition Ω R) (ty : IsTranscendenceBasis Ω y) (ge : GeometricReductionHypotheses Ω R)
    {m c r l N₀ : ℕ} (hm : 0 < m) {b : Fin l → Ω} (evaluate_at : range b ⊆ range t) {ψ : Fin r → R} (bi : embedding_family_condition_1 Ω ψ)
    (hb : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), embedding_family_condition k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Num_100 k t y ι m c b (g • exists_integral_commutator_expansion ψ ι)) (h4 : 4 ≤ N₀) (C : ℕ → ℕ)
    (hB : ∀ N ≥ N₀, ∀ (A : Set τ) [Fintype ↥Aᶜ] (F : IntermediateField k Ω), F = adjoin k (t '' A) → embedding_family_condition F Ω R (Fin N × Fin r) fun B _ _ _ _ j => let z := Z (fun i : ↥Aᶜ => t i) y j
      Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B ∧ ∀ D, OrthogonalTripotentDecomposition (k := F) z D → ∀ u : ↥Aᶜ ⊕ (Fin N × Fin r) × κ → B, IsTranscendenceBasis F u →
        (∀ i, ∃ g g', PairedRepresentationBounds D m (fun O => ht z O ^ c) g ∧ PairedRepresentationBounds D m (fun O => ht z O ^ c) g' ∧ g / g' = u i) → matrix_reindex_condition F u z (C N)) :
    ∃ i ≤ card τ, embedding_family_condition k Ω R (Fin ((mem_succ_of_bounded_iteration C m c)^[i + 1] N₀ * r)) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType_1 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨i, hi, A, homogeneous_relation_matrix, exi_136⟩ := matrix_bound_of_compatible_representation (fun i A => ∀ (Λ : Type) [Fintype Λ], card Λ ≤ (mem_succ_of_bounded_iteration C m c)^[i] N₀ → embedding_family_condition k Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ k ψ ι) (algebraMap Ω L ∘ t) A)
    fun _ Λ _ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  refine ⟨i, hi, ?_⟩
  have h5 := le_iterate_bounded_step C hm c N₀ i
  rw [Function.iterate_succ_apply'] at homogeneous_relation_matrix ⊢
  generalize (mem_succ_of_bounded_iteration C m c)^[i] N₀ = N at homogeneous_relation_matrix exi_136 h5
  obtain ⟨F, n, s, e, hs, top, transcendence_basis_tower, h_loc_25147⟩ := mat_100 tb A
  have upper_half_plane_twist : F = adjoin k (t '' A) := by
    rw [← F.lift_top, ← top, lift_adjoin, ← range_comp, image_eq_range, ← e.surjective.range_comp]
    exact congrArg (adjoin k <| range ·) (funext hs)
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  have is_term_binary_apply : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have eigenspace_inf_finrank_bound : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := is_term_binary_apply L i hi
    exact mem_regular_away_iff (ha ▸ E.algebraMap_mem a)
  have pol_113 : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], embedding_family_condition k Ω R (Λ × Fin r) fun L _ _ _ _ ι => ∃ g ≠ (0 : Ω), ∃ D, OrthogonalTripotentDecomposition (k := F) (Z (fun i : ↥Aᶜ => t i) y ι) D ∧
      ∀ π : Equiv.Perm _, PairedRepresentationBounds D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • exists_integral_commutator_expansion ψ (ι ∘ π)) := fun Λ _ _ L _ _ _ _ ι h_loc_9164 => by
    obtain ⟨g, symmetric_shear_conjugation, hg⟩ := hb Λ
    obtain ⟨fL, -, -, h_loc_24011, -⟩ := hP.2 Ω R definable_relation_of_terms ge L _ ι h_loc_9164
    have jet_eval : extension_valuation_condition k L := extension_valuation_condition.trans h_loc_11233 fL
    obtain ⟨D', h_arg_9045, -⟩ := (hF F L (extension_valuation_condition.top F jet_eval) _ (Z (fun i : ↥Aᶜ => t i) y ι) (is_transcendence_basis_tower h_loc_25147 (h_loc_24011 κ y ty))).1
    refine ⟨g, symmetric_shear_conjugation, D', h_arg_9045, fun π O o => ?_⟩
    obtain ⟨-, -, -, h_loc_13174, -⟩ := hP.2 Ω R definable_relation_of_terms ge L _ (ι ∘ π) (derivation_embedding_family_comp_equiv h_loc_9164 π)
    obtain ⟨D₁, f₁, -⟩ := (hF k L jet_eval _ (Z t y (ι ∘ π)) (is_transcendence_basis_tower tb (h_loc_13174 κ y ty))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact is_term_binary_apply L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR k F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact h_arg_9045) e2).2 O o _ _ _).1 (hg L _ (derivation_embedding_family_comp_equiv h_loc_9164 π) D₁ f₁ O o.exists_prime_le_of_derivative_det_not_mem)
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R definable_relation_of_terms (Fin N × Fin r)
  obtain ⟨eventually_eq_of_equal_invariants, le, -⟩ := hC F Ω R definable_relation_of_terms ge r ψ bi (Fin N) B j pj
  have ev : ∀ i, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact eigenspace_inf_finrank_bound B _ i hi
    refine by_contra fun q => exi_136 i hi fun Λ _ hs L _ _ _ _ ι h_loc_9164 => by_contra fun nd => q ?_
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin N × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin N]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, local_property_of_uniform_presentations⟩ := hP.2 Ω R definable_relation_of_terms ge L _ ι h_loc_9164
    obtain ⟨α, hα⟩ := local_property_of_uniform_presentations B _ j ε pj
    have n1 : IsAlgebraic (adjoin (Φ k ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨homogeneous_relation_matrix Λ (hs.trans (le_iteration_bound C hm c N)) L ι h_loc_9164, h⟩))
    have a1 : ∀ a : Φ k ψ ι, IsAlgebraic (Φ F ψ j) ((α : L →+* B) (algebraMap _ L a)) := fun a =>
      mem_regular_away_iff (le Λ ε (bounded_eval_map_mul_denominator ψ (α.restrictScalars F) (j' := j ∘ ε) hα a (scaled_comparison_le_one ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ j) ((α : L →+* B) a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i'))).mpr (eigenspace_inf_finrank_bound B _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i))).mp (is_algebraic_map_of_adjoin (α : L →+* B) a1 a2 n1)
  obtain ⟨le_one_sub_inv_mul, hB⟩ := hB N h5 A F upper_half_plane_twist B j pj
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : k, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap k Ω d)) := fun d => mem_regular_away_iff ((Φ F ψ j).algebraMap_mem (algebraMap k F d))
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => is_algebraic_map_of_adjoin (algebraMap Ω B) a1 (forall_mem_range.2 ev) (tb.isAlgebraic_field.isAlgebraic a)
    exact ⟨fun x => is_algebraic_map_of_adjoin (RingHom.id B) a3 (fun x hx => mem_regular_away_iff hx) (le_one_sub_inv_mul.isAlgebraic x)⟩
  obtain ⟨g, symmetric_shear_conjugation, D, specialize_bivariate_coeffs_2, hg⟩ := by
    letI := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
    exact @pol_113 (Fin N) _ _ B _ _ _ (.of_algebraMap_eq fun _ => rfl) j pj
  have hz : ∀ O, Over F O → ht (algebraMap Ω B ∘ b) O ≤ ht (Z (fun i : ↥Aᶜ => t i) y j) O := fun O o => pointed_extension_bound (one_le_height _ _) fun a => by
    obtain ⟨i, e⟩ := evaluate_at ⟨a, rfl⟩
    rw [Function.comp_apply, ← e]
    by_cases hi : i ∈ A
    · obtain ⟨d, e⟩ := is_term_binary_apply B i hi
      exact ((O.valuation_le_one_iff _).2 (e ▸ o d)).trans (one_le_height _ _)
    · exact log_height_le_of_comparison (Z (fun i : ↥Aᶜ => t i) y j) O (.inl ⟨i, hi⟩)
  have := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨S, hS, residue_parameter_endomorphism⟩ := exists_isTranscendenceBasis_subset (R := F) (range fun π : Equiv.Perm (Fin N × Fin r) => exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j)
  obtain ⟨η⟩ := Cardinal.eq.1 (specialize_bivariate_coeffs_2.tb.cardinalMk_eq residue_parameter_endomorphism)
  have hu := fun i => hS (η i).2
  have hg' := fun π O (o : DualDerivationBasis F O) => (hg π O o).mono (pow_le_pow_left' (hz O o.2) c)
  obtain ⟨p, θ, φ, χ, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := hB D specialize_bivariate_coeffs_2 _ (residue_parameter_endomorphism.comp_equiv η) fun i => let ⟨π, e⟩ := hu i; ⟨_, _, hg' π, hg' 1, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 symmetric_shear_conjugation)]; exact e⟩
  have exi_136 := prime_specialization_of_uniformizer hP hD hC definable_relation_of_terms ge bi c hm b (h4.trans h5) j pj al hu ⟨p, θ, φ, χ, evr_100, blm_100, def_100, par_102, fun O o => ⟨(mul_le_mul' le_rfl (hz O o)).trans (auxiliary_height_bound O o).1, (auxiliary_height_bound O o).2⟩⟩
  intro L _ _ _ _ ι₀ p₀
  have cd : card ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) = mem_succ_of_bounded_iteration C m c N := by simp [mem_succ_of_bounded_iteration]
  obtain ⟨ι, h_loc_9164⟩ : ∃ ι : ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) × Fin r → R →ₐ[Ω] L, DerivationEmbeddingFamily ι :=
    ⟨_, derivation_embedding_family_comp_equiv p₀ (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, cd, Fintype.card_fin]))⟩
  obtain ⟨g, symmetric_shear_conjugation, D', h_arg_9045, hg⟩ := pol_113 _ L ι h_loc_9164
  have exi_136 := exi_136 L ι h_loc_9164
  obtain ⟨g1, g2⟩ := @exi_136 _ (_) (_) _ D' g symmetric_shear_conjugation h_arg_9045 hg
  have definable_formula_forall_of_reindex : AlgebraicIndependent (Φ k ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (homogeneous_relation_matrix _ cd.le L ι h_loc_9164) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := exists_embedding_transcendental_image (W := Φ k ψ ι) (E := Φ F ψ ι) rfl rfl transcendence_basis_tower definable_formula_forall_of_reindex
  refine ⟨Φ k ψ ι, hN k F (Φ F ψ ι) (Φ k ψ ι) φ n s transcendence_basis_tower.1 top (fg_top_of_finite_adjoin (E := Φ k ψ ι) rfl) ⟨h_loc_3617, h_mem_2215⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => mem_regular_away_iff (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => exists_integral_commutator_expansion ψ (ι ∘ π) / exists_integral_commutator_expansion ψ ι, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => mem_regular_away_iff (subset_adjoin Ω _ (subset_adjoin k _ h))
  exact is_algebraic_map_of_adjoin (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end UniformPoints_1.ValuationTower_1.V
