import P.PairedRepresentationBounds_M39760
import P.ValuationPowDegreeLeOfTotalDegreeLe_M23748

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.LocalSubgroupData
open Matrix BinaryPolynomial_1
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal PlaceSpecialization)
variable {g l : ℕ} [Fact l.Prime]

theorem padic_transform_mem {G : Set (upper_half_plane_relation g ℚ_[l])} (h : ∀ x ∈ G, coefficient_bound_of_algebraic_independence x = -x) {x : upper_half_plane_relation g ℚ_[l]} (m : x ∈ padic_matrix_set_transform G) : coefficient_bound_of_algebraic_independence x ∈ padic_matrix_set_transform G := by
  obtain ⟨⟨x', n⟩, s, p⟩ := m
  have a : ∀ x ∈ Algebra.adjoin ℚ_[l] G, coefficient_bound_of_algebraic_independence x ∈ Algebra.adjoin ℚ_[l] G := fun x m => by
    obtain ⟨y, a, b⟩ := exists_adjoint_in_adjoin (Q := J (Fin g) ℚ_[l])
      (fun x m => ⟨-x, neg_mem (Algebra.subset_adjoin m), by rw [transpose_mul_symplectic_form, h x m]⟩) m
    rwa [valuation_control_of_series_evaluation b]
  have k : ∀ {a b : upper_half_plane_relation g ℚ_[l]}, (∀ z ∈ G, a * z * b ∈ G) → ∀ z ∈ G, coefficient_bound_of_algebraic_independence b * z * coefficient_bound_of_algebraic_independence a ∈ G := fun e z m => by
    have := h _ (e z m)
    rw [total_degree_mul_le_of_add_le, total_degree_mul_le_of_add_le, h z m, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    rw [this]; exact e z m
  refine ⟨⟨coefficient_bound_of_algebraic_independence x', a _ n.m, a _ n.m', by rw [← total_degree_mul_le_of_add_le, n.symm.i, singleton_weight_matrix_equals_diagonal],
    fun z m => ⟨k (fun z m => (n.g z m).2) z m, k (fun z m => (n.g z m).1) z m⟩⟩, s, fun j => ?_⟩
  have e : ∀ j : ℕ, coefficient_bound_of_algebraic_independence x ^ j = coefficient_bound_of_algebraic_independence (x ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, singleton_weight_matrix_equals_diagonal]
    | succ j ih => rw [pow_succ, ih, pow_succ', total_degree_mul_le_of_add_le]
  rw [bounded_complexity_polynomial_locus, e, coefficient_bound_of_algebraic_independence, ← smul_mul_assoc, ← mul_smul_comm]
  exact row_array_diagonal_iff (p j)
theorem padic_transform_image_mem {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ) {G : Set (Matrix ι ι ℚ_[l])}
    {x : Matrix κ κ ℚ_[l]} (m : x ∈ padic_matrix_set_transform (Ψ '' G)) : ∃ a ∈ padic_matrix_set_transform G, Ψ a = x := by
  obtain ⟨⟨x', m, m', e, n⟩, p⟩ := m
  rw [← AlgHom.map_adjoin, Subalgebra.mem_map] at m m'
  obtain ⟨a, m, rfl⟩ := m
  obtain ⟨a', m', rfl⟩ := m'
  refine ⟨a, ⟨⟨a', m, m', i (by rw [map_mul, map_one, e]), fun z c => ?_⟩, integral_of_injective_map Ψ i p⟩, rfl⟩
  simpa only [← map_mul, i.mem_set_image] using n _ ⟨z, c, rfl⟩

theorem finite_type_of_prime_matrix (l1 : SiegelGeometry.coefficientNorm_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (r1 : prime_matrix_condition_26) : paired_representation_preserving_relations := fun D g =>
  ⟨(Fintype.card (power_series_order_ideal g)).factorial, fun y U ρ τ i u M M0 => by
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, is_compatible_lie_extension, o⟩ := exists_uniform_lattice_bound_1 u.re.1.1.2.1 ((lie_normalizer_reduction_1 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (power_series_order_ideal g)).factorial_pos
  generalize (Fintype.card (power_series_order_ideal g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (IndependentResidueFamily U ρ i m l), (N : ℚ_[l]) • x ∈ padic_matrix_subring l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (IndependentResidueFamily U ρ i m l ∪ padic_matrix_set_transform (IndependentResidueFamily U ρ i m l)), bounded_complexity_polynomial_locus s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := exists_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (IndependentResidueFamily U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd is_compatible_lie_extension.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := LocalMatrixAlgebraData.compare_compatible_matrix_images ⟨e, by rw [z.integral_and_residue_independent m l m0]; exact ⟨_, _, d.eval_eq_zero_of_aeval_eq_zero_of_indep⟩, s, fun x h => by
      have := factor_quotient_derivative (inv_cast_mem_padic_integers_of_coprime c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_common_integral_basis (fun l _ => Submonoid.closure (IndependentResidueFamily U ρ i m l ∪ {x ∈ padic_matrix_set_transform (IndependentResidueFamily U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) is_compatible_lie_extension) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact factor_quotient_derivative (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact factor_quotient_derivative (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := exists_natural_matrix_embedding map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have c := (l1 g).1 τ u.re.2.1
  have p : IntegralFieldRealization y U ρ i (J (Fin g) ℚ) (SiegelGeometry.complex_of_rooted_direction_system τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [map_symplectic_form_1]; exact c.2.2.1, fun x h => (tendsto_inv_pow_at_top_zero D g U ρ y τ u.re x h).2⟩, u.un, u.complex_of_rooted_direction_system⟩
  obtain ⟨τ', -, u'⟩ := p.exists_period_isogeny_data E
  have q : ∀ (l : ℕ) [Fact l.Prime], IndependentResidueFamily U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' IndependentResidueFamily U ρ i m l :=
    fun l _ => chart_map_eq_image (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ IndependentResidueFamily U ρ i m l, coefficient_bound_of_algebraic_independence x = -x := fun l _ x h =>
    place_specialization_iff_neg.1 (specialization_of_mem_chart u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := unit_equation_ratio_height_le l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← coefficient_bound_of_algebraic_independence, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := padic_transform_image_mem _ (E.inj _) h
    exact e _ _ x (unit_equation_ratio_height_le l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (unit_equation_ratio_height_le l _ (Submonoid.subset_closure (.inr ⟨padic_transform_mem (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (map_mod_principal ℂ A) (by rw [← E.map]; exact n))⟩

end finite_scale_index.ClosedProjectiveEmbedding.LocalSubgroupData
