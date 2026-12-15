import P.ValuationIntertwiningErrorLe_M89562

noncomputable section
namespace w_arith.UniformTestBounds
namespace ValuationLattice_1
open has_bounded_polynomial_representation.V Module IsLocalRing IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem finsum_cover_eq_sum_subtype {M : Type} [AddCommMonoid M] [Fintype ↥(exists_bounded_irreducible_cover W f)] (g : ValuationExtensionWithFrame L W → M) :
    ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, g V = ∑ V : ↥(exists_bounded_irreducible_cover W f), g V.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem finrank_pi_eq_sum {k ι : Type} [Field k] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (h : ∀ i, FiniteDimensional k (M i)) :
    finrank k (∀ i, M i) = ∑ i, finrank k (M i) := Module.finrank_pi_fintype k

def residue_coordinate_map_1 (c : ResidueDerivationData_1 W f) : valuation_intertwining_error_le c →ₗ[ResidueField W] ((V : ↥(exists_bounded_irreducible_cover W f)) → V.1.extended_coordinate_values) :=
  LinearMap.pi fun V => (galois_double_theta_translate (c.E V.1)).subtype.comp (LinearMap.proj V)

variable [IsAlgClosed (ResidueField W)] [∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values]

theorem residue_coordinate_independence (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W)) (hN : ∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f)
    [Fintype ↥(exists_bounded_irreducible_cover W f)] {n : ℕ} (y : Fin n → ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values) (hy : ∀ i, c.extension_values_compatible (y i))
    (hi : LinearIndependent (ResidueField W) fun i (V : exists_bounded_irreducible_cover W f) => y i V.1) :
    n ≤ finrank (ResidueField W) ((SubspaceDivisorData f N).comap (residue_evaluation_linear_map c N hN)) := by
  let z : Fin n → valuation_intertwining_error_le c := fun i V => ⟨y i V.1, (hy i).1 V.1 V.2⟩
  have hz : ∀ i, z i ∈ (SubspaceDivisorData f N).comap (residue_evaluation_linear_map c N hN) := fun i b b' e => by
    rw [local_coordinate_ratio, local_coordinate_ratio]
    exact (hy i).2 b.1 b'.1 (hN _ b.2) (hN _ b'.2) e
  have h1 : LinearIndependent (ResidueField W) z := LinearIndependent.of_comp (residue_coordinate_map_1 c) hi
  have h2 : LinearIndependent (ResidueField W)
      fun i => (⟨z i, hz i⟩ : ↥((SubspaceDivisorData f N).comap (residue_evaluation_linear_map c N hN))) :=
    LinearIndependent.of_comp ((SubspaceDivisorData f N).comap (residue_evaluation_linear_map c N hN)).subtype h1
  simpa using h2.fintype_card_le_finrank

variable [CharZero (ResidueField W)]

theorem residue_finrank_bound_of_degree (blo_104 : NormalizedMomentBounds) (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W)) (hN : ∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f)
    [Fintype ↥(exists_bounded_irreducible_cover W f)] (hd : ∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g - 1 + (N.card : ℤ) ≤ (c.E V).degree) :
    (finrank (ResidueField W) ((SubspaceDivisorData f N).comap (residue_evaluation_linear_map c N hN)) : ℤ) + ∑ V : ↥(exists_bounded_irreducible_cover W f), (V.1.g - 1) + N.card ≤
      ∑ V : ↥(exists_bounded_irreducible_cover W f), (c.E V.1).degree + (N.image fun b => b.exists_column_choice_for_det_product f).card := by
  have hr : LinearMap.range (residue_evaluation_linear_map c N hN) ⊔ SubspaceDivisorData f N = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup_left ?_
    refine irreducible_cover_bound blo_104 c N hN Set.univ (fun V hV _ => ?_) v fun b hb => absurd (Set.mem_univ _) hb
    have h1 := hd V hV
    have h2 := Finset.card_filter_le N fun b => b.1 = V
    omega
  have h1 := count_1 (residue_evaluation_linear_map c N hN) (SubspaceDivisorData f N) hr
  have h2 := finrank_divisor_data_le_card_image f N
  have h3 : finrank (ResidueField W) (↥N → ResidueField W) = N.card := by simp
  have h4 : finrank (ResidueField W) (valuation_intertwining_error_le c) = ∑ V : ↥(exists_bounded_irreducible_cover W f), lie_residual_commutes (c.E V.1) :=
    finrank_pi_eq_sum (fun V : ↥(exists_bounded_irreducible_cover W f) => ↥(galois_double_theta_translate (c.E V.1))) fun _ => inferInstance
  have h5 : ((∑ V : ↥(exists_bounded_irreducible_cover W f), lie_residual_commutes (c.E V.1) : ℕ) : ℤ) + ∑ V : ↥(exists_bounded_irreducible_cover W f), (V.1.g - 1) =
      ∑ V : ↥(exists_bounded_irreducible_cover W f), (c.E V.1).degree := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have a := hd V.1 V.2
    have e : V.1.g = prime_matrix_condition_of_siegel_geometry (ResidueField W) V.1.extended_coordinate_values := rfl
    have := (blo_104 (ResidueField W) V.1.extended_coordinate_values).1 (c.E V.1) (by omega)
    omega
  omega

end ValuationLattice_1
open ValuationLattice_1 has_bounded_polynomial_representation.V Module IsLocalRing IntermediateField
open scoped Classical

theorem dedekind_bound_of_prime_sections (h : PrimeSectionTests) : number_ring_ideal_condition_1 := by
  intro K L _ _ _ _ _ _ W hW f hf c N hN
  obtain ⟨hA, hC, hV, -⟩ := h.basic K L W hW
  have := fun V : ValuationExtensionWithFrame L W => (hV V).1
  have : Fintype ↥(exists_bounded_irreducible_cover W f) := (h.closure K L W hW f hf).1.fintype
  obtain ⟨hS, ⟨p, -, map_polynomial_coefficients_2, pE⟩, hT⟩ := h.sections K L W hW f hf
  have hF := (h.frame K L W hW f hf).1
  have tr : ∀ V ∈ exists_bounded_irreducible_cover W f, Transcendental (ResidueField W) (V.dist_le_of_rare_residue_error f) := fun V hm => ((hV V).2.2.1 f).1 hm
  have pd : ∀ V ∈ exists_bounded_irreducible_cover W f, (p.E V).degree = finrank (ResidueField W)⟮V.dist_le_of_rare_residue_error f⟯ V.extended_coordinate_values := fun V hm => by
    rw [pE V hm, degree_eq_finrank (tr V hm)]
  have p1 : ∀ V ∈ exists_bounded_irreducible_cover W f, 1 ≤ (p.E V).degree := fun V hm => by
    rw [pd V hm]
    have := finite_dimensional_adjoin_transcendental (tr V hm)
    exact_mod_cast finrank_pos
  have zero_free_polydisc_iff_ring_bifiltration : ∑ V : ↥(exists_bounded_irreducible_cover W f), (p.E V.1).degree = p.D.degree := by
    rw [map_polynomial_coefficients_2, degree_eq_finrank hf, ← hF, finsum_cover_eq_sum_subtype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun V _ => pd V.1 V.2
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, 0 ≤ n ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g - 1 + (N.card : ℤ) - (c.E V).degree ≤ n := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun V : ↥(exists_bounded_irreducible_cover W f) =>
      2 * V.1.g - 1 + (N.card : ℤ) - (c.E V.1).degree).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun V hm' => (hm ⟨⟨V, hm'⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨d, -, cartan_type_d_apply, deriv_adjoint_exponential⟩ := hT c p n
  have de : ∀ V, (d.E V).degree = (c.E V).degree + n * (p.E V).degree := fun V => by
    rw [deriv_adjoint_exponential, map_add, map_zsmul, smul_eq_mul]
  have exists_continuous_polynomial_divided_difference : d.D.degree = c.D.degree + n * p.D.degree := by rw [cartan_type_d_apply, map_add, map_zsmul, smul_eq_mul]
  have h1 := residue_finrank_bound_of_degree h.exists_nonsingular_derivative_matrix d N hN fun V hm => by
    have a := hn V hm
    have b := mul_le_mul_of_nonneg_left (p1 V hm) n0
    rw [de]
    linarith
  obtain ⟨e, -, -, embed_doubled_index, eval_sum_smul_basis⟩ := h.lattice K L W hW f hf (galois_double_theta_translate d.D) inferInstance
  have he : ∀ i, bounded_adjoin_representation W.toSubring e (e i) := fun i =>
    ⟨Pi.single i 1, fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _, by simp [Pi.single_apply]⟩
  have h2 := residue_coordinate_independence d N hN (fun i V => V.dist_le_of_rare_residue_error (e i))
    (fun i => ((hS d).2 (e i) ((eval_sum_smul_basis _).1 (he i)).1 ((eval_sum_smul_basis _).1 (he i)).2).2) embed_doubled_index
  have h3 := local_section_differential d.D
  have h4 : ∑ V : ↥(exists_bounded_irreducible_cover W f), (d.E V.1).degree =
      ∑ V : ↥(exists_bounded_irreducible_cover W f), (c.E V.1).degree + n * p.D.degree := by
    rw [← zero_free_polydisc_iff_ring_bifiltration, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ => de V.1
  have h5 : (lie_residual_commutes d.D : ℤ) ≤ finrank (ResidueField W) ((SubspaceDivisorData f N).comap (residue_evaluation_linear_map d N hN)) := by exact_mod_cast h2
  rw [finsum_cover_eq_sum_subtype, finsum_cover_eq_sum_subtype]
  linarith

end w_arith.UniformTestBounds
