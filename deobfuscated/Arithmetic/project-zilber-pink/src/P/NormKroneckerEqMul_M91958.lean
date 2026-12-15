import P.SpecializesOfNormalizedMonomials_M45823
import P.ExistsCommonAlgebraicGermScaling_M80438
import P.IsBoundedIndependentPresentation_M42782
import P.PolynomialExpressionBoundMapOfMonomial_M87061
import P.FieldRangeLeOfRatiosGenerate_M97992
import P.IsIntegralOfPrimeLocalTests_M79898

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.M.PolynomialAlgebras
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.constantZero_1 finite_scale_index.exists_large_orbit_image_subset finite_scale_index.IntegralValuations MvPolynomial Set Function Matrix AckermannBounds_1
open Algebra (adjoin subset_adjoin adjoin_le)
open Fintype (card)
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {B b : ℕ}

theorem hom (t : Finset (m.κ →₀ ℕ)) (c : (m.κ →₀ ℕ) → Alg_100) (n : ℕ) (h : ∑ d ∈ t, c d • d.prod (fun i n => m.z i ^ n) = 0) :
    ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => m.z i ^ n) = 0 := by
  have g : ∀ d : m.κ →₀ ℕ, T.ideal_tuple_condition d.degree (d.prod fun i n => m.z i ^ n) := fun d s x => by
    have : ∀ i, T.ev (s • x) (m.z i) = s.1 ^ 1 * T.ev x (m.z i) := fun i => m.map_zeta_ratio_inv_action i s x
    simp only [Finsupp.prod, map_prod, map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
    rfl
  have := congrArg (fun f => (T.recursive_weight_bound f).coeff n) h
  simp only [map_sum, map_smul, fun d => weight_eq_monomial (g d), Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_monomial, map_zero, Polynomial.coeff_zero, smul_ite, smul_zero] at this
  rwa [Finset.sum_filter]
theorem exists_bounded_conjugate_fields : IsField (algebraic_valuation_subring ⊤ K) := ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
  Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩
theorem transfer_definable_iff_from_distinguished_model (h : LieDirectSumDecomposition (algebraic_valuation_subring ⊤ K) m.z) (f : FiniteDimensional ℚ K) : m.matrix_abs_value K := ⟨f, fun _ u => h.algebraic_independent_of_adjoin_eq_top exists_bounded_conjugate_fields fun f v => (vanishing_of_monomial_relations _ f).1 (u v)⟩
theorem exists_bounded_monomial_representation (a : Alg_100) (u : a ∈ algebraic_valuation_subring ⊤ K) : a ∈ algebraic_valuation_subring V K ∨ a⁻¹ ∈ algebraic_valuation_subring V K :=
  (V.mem_or_inv_mem a).imp (fun h => ⟨h, u.2⟩) fun h => ⟨h, K.inv_mem u.2⟩
theorem exists_fraction_of_adjoin_eq (h : LieDirectSumDecomposition (algebraic_valuation_subring ⊤ K) m.z) : ∃ S, LinearIndepOn Alg_100 id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.algebraic_relation_of_cofinite_specializations V K') S :=
  (homogeneous_relation_of_graded_vanishing (O := algebraic_valuation_subring V ⊤) (fun a => exists_bounded_monomial_representation a ⟨trivial, trivial⟩) h exists_bounded_conjugate_fields (hom m)).imp fun S u => ⟨u.1, fun K' l f =>
    (vanishing_of_monomial_relations _ f).trans ((u.2 (algebraic_valuation_subring V K') (fun _ a => ⟨a.1.1, l a.2.2⟩) f).trans (frobenius_semilinear_generation _ S f).symm)⟩
theorem matrix_vector_perturbation_expansion {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (a : Fin r) : (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) a = ∑ i, π a i • m.z i :=
  Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm
theorem coeff_succ_of_x_add_constant {S : Type} [CommRing S] (a : S) (i : ℕ) :
    (Polynomial.X + Polynomial.C a).coeff (i + 1) = ((if i = 0 then 1 else 0 : ℤ) : S) := by
  rcases i <;> simp [Polynomial.coeff_X]
theorem lowering_bound_of_sum_eq_zero {a : ℕ} (l : 1 ≤ a) {f f' : T.R} (p : GermExpressionBound m a f') (e : f + f' = 0) : lowering_eq_inv_smul_raising m a f := by
  refine ⟨Polynomial.X + Polynomial.C f', Polynomial.monic_X_add_C _, (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_,
    by rwa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]⟩
  rcases i with _ | i
  · rwa [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  · have : is_dependent_over_set a ((if i = 0 then 1 else 0 : ℤ) : Alg_100) := exists_int_eq_coordinate (by rw [abs_le]; split_ifs <;> omega) l
    exact ⟨C _, germ_bound_const (σ := m.κ) this, by rw [coeff_succ_of_x_add_constant, aeval_C, map_intCast]⟩
theorem lowering_bound_of_bounded_linear_combination (o : ContainsSpecialLinear_1 B) (n : card m.κ ≤ B) {c : m.κ → ℤ} (h : ∀ i, |c i| ≤ B) : lowering_eq_inv_smul_raising m (A 1 B) (∑ i, c i • m.z i) :=
  lowering_bound_of_sum_eq_zero m (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations o (by omega)) (bounded_linear_binomial (k := Alg_100) o n m.z (c := fun i => -c i) fun i => (abs_neg _).trans_le (h i))
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun i _ => by rw [neg_smul, add_neg_cancel]))

theorem g_of_lefschetz_and_symmetric_operators (val : ∀ K, ValuationRing (algebraic_valuation_subring V K)) {r : ℕ} {x : Fin r → T.R} {y : T.R} (o : ContainsSpecialLinear_1 B) (n : card m.κ ≤ B) (n' : r ≤ B)
    (wei_121 : ∀ o : Option _, ∃ c : m.κ → ℤ, (∀ i, |c i| ≤ B) ∧ o.elim y x = ∑ i, c i • m.z i) (deformed_anticommutator : AlgebraicIndependent Alg_100 x)
    (hs : ∀ i, Polynomial.aeval y (minpoly (adjoin Alg_100 (range x)) y).derivative * m.z i ∈ adjoin (adjoin Alg_100 (range x)) {y})
    (q : Option m.κ → Polynomial (MvPolynomial (Fin r) Alg_100)) (hq : ∀ o, (q o).Monic ∧ Irreducible (q o) ∧ (q o).natDegree ≤ B ∧
      (∀ i, ZeroFreePolydisc B ((q o).coeff i)) ∧ (q o).eval₂ (aeval x : _ →ₐ[Alg_100] T.R) (o.elim y m.z) = 0)
    (transform_generated_degree : LieDirectSumDecomposition (algebraic_valuation_subring ⊤ K) m.z) (l : A 9 B ≤ b) (al : ∀ c, is_dependent_over_set b c → c ∈ algebraic_valuation_subring V K) (row : bounded_block_product_decomposition (algebraic_valuation_subring V ⊤) b)
    (lin : ∀ P : MvPolynomial m.κ (algebraic_valuation_subring V ⊤), ZeroFreePolydisc b (map (algebraic_valuation_subring V ⊤).subtype P) → ∀ c ∈ adjoin Alg_100 (range m.z),
      aeval m.z P * c ∈ adjoin (algebraic_valuation_subring V ⊤) (range m.z) → ∃ c' ∈ adjoin (algebraic_valuation_subring V ⊤) (range m.z), aeval m.z P * c' = aeval m.z P * c)
    {x₀ : T.X} (exists_bounded_eliminant_of_invariant_family : m.WittCoordinateLift V x₀) : (m.map_aeval_eq_zero_of_ker_le V ⊤).IsPrime ∧
      let A₀ := Subring.closure ((T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ range x)
      (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤, D.1 = Polynomial.aeval y (minpoly A₀ y).derivative →
        D ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ ∀ i, D.1 * m.z i ∈ adjoin A₀ {y} := by
  generalize hD : Polynomial.aeval y (minpoly (adjoin Alg_100 (range x)) y).derivative = D at hs
  obtain ⟨bracket_quadratic_form_le, real_coordinate, period_lattice_transform, qs, eva_104⟩ := hq none
  obtain ⟨definable_exists_finite_coefficient_data, hk, D1, padic_field_derivation, e2⟩ := exists_map_of_cone_preserving deformed_anticommutator bracket_quadratic_form_le real_coordinate eva_104 hD.symm
  have galois_valuation_estimate : card (Fin r) ≤ B := (Fintype.card_fin r).trans_le n'
  have no : card (Option (Fin r)) ≤ A 1 B := Fintype.card_option.trans_le (NumberFieldPolynomials_5.ad (j := 0) o galois_valuation_estimate (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations o (by omega)))
  have p1 := zero_free_polydisc_option_of_coeff (NumberFieldPolynomials_5.exi_138 (j := 1) o) (NumberFieldPolynomials_5.polynomial_sum_range_bound (Polynomial.natDegree_derivative_le _ |>.trans (Nat.sub_le _ _) |>.trans period_lattice_transform)) (period_mul_vec_eq_zero o galois_valuation_estimate period_lattice_transform qs)
  rw [NumberFieldPolynomials_5.iterate_bound_add] at p1
  have tez_100 : ∀ (O : Subring Alg_100) (o : Option _), o.elim y x ∈ adjoin O (range m.z) := fun O o => (wei_121 o).elim fun c u =>
    u.2 ▸ sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  have D2 : ∀ O, algebraic_valuation_subring V K ≤ O → D ∈ adjoin O (range fun o : Option _ => o.elim y x) := fun O u =>
    D1 ▸ aeval_mem_adjoin_of_coeff_mem _ fun d => u (al _ (is_dependent_over_set_mono_1 (p1.2 d) ((NumberFieldPolynomials_5.up le_rfl).trans l)))
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_injective_aeval_in_adjoin (O := algebraic_valuation_subring V K) deformed_anticommutator q (fun o => (hq o).1)
    (fun o i d => al _ (is_dependent_over_set_mono_1 (((hq o).2.2.2.1 i).2 d) ((NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans l))) (fun o => (hq o).2.2.2.2) definable_exists_finite_coefficient_data hD.symm padic_field_derivation exists_bounded_monomial_representation
    (fun i => transform_generated_degree.exists_prime_le_of_derivative_det_not_mem exists_bounded_conjugate_fields (tez_100 _) (mul_mem (adjoin_le (range_subset_iff.2 (tez_100 _)) (D2 _ fun _ a => ⟨trivial, a.2⟩))
      (subset_adjoin (mem_range_self i))) (e2 _ (hs i))) _ (vanishing_of_monomial_relations _)
  have h_loc_18757 : ∀ c, is_dependent_over_set b c → c ∈ algebraic_valuation_subring V ⊤ := fun c u => ⟨(al c u).1, trivial⟩
  obtain ⟨ν, v1, v2, v3⟩ := exists_polynomial_lift_specializing (NumberFieldPolynomials_5.exi_138 (j := 1) o) no (zero_free_polydisc_option_of_coeff o period_lattice_transform qs) ((MulEquiv.irreducible_iff (optionEquivLeft Alg_100 (Fin r)).symm).2 real_coordinate)
    (fun c u => h_loc_18757 c (is_dependent_over_set_mono_1 u ((NumberFieldPolynomials_5.up le_rfl).trans l))) (NumberFieldPolynomials_5.iterate_bound_add.trans_le l) row
  choose c c1 c2 using wei_121
  choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using fun a => bounded_linear_binomial (k := Alg_100) o n m.z (c1 a)
  have p2 := closed_projective_embedding_mono (zero_free_polydisc_bind_1 (NumberFieldPolynomials_5.polynomial_sum_range_bound n) (NumberFieldPolynomials_5.up no) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations o (by omega)) (fun a => closed_projective_embedding_mono (scaled_corrections_mem_valuation_subring a) (NumberFieldPolynomials_5.up le_rfl)) p1) ((NumberFieldPolynomials_5.up (specializes_of_normalized_monomials o 2)).trans l)
  obtain ⟨Q, hQ⟩ := lift fun d => h_loc_18757 _ (p2.2 d)
  have number_field_extension_property : aeval m.z Q = D := by
    rw [← map_aeval_int_1, hQ, aeval_bind₁, ← D1]
    exact congrArg (aeval · _) (funext fun a => ((c2 a).trans (BinaryPolynomial_1 a)).symm)
  have weierstrass_invariants_and_torsion_mem := derivation_frame_base_change (𝔪 := homogeneous_relation_matrix V) padic_field_derivation (number_field_extension_property ▸ lin Q (hQ ▸ p2))
  have n0 : (1 : T.R) ∉ homogeneous_relation_matrix V • (adjoin (algebraic_valuation_subring V ⊤) (range m.z)).toSubmodule := fun t => by
    obtain ⟨c, u, f, v, e⟩ := tendsto_of_flat_valuation_transfer t
    have a : T.ev x₀ f ∈ V := (Subring.closure_le (t := V.toSubring.comap (T.ev x₀ : T.R →+* ℂ))).2 (by
      rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
      exacts [(congrArg (· ∈ V) ((T.ev x₀).commutes c)).mpr u.1, exists_bounded_eliminant_of_invariant_family.1 i]) ((vanishing_of_monomial_relations _ f).2 v)
    have := congrArg (fun f => V.valuation (T.ev x₀ f)) (show 1 = c.1 • f from e)
    simp only [map_one, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (mem_relation_matrix_iff.1 u) ((V.valuation_le_one_iff _).2 a)).ne' this
  refine ⟨⟨fun t => n0 ((exists_finite_eval_expansion m (a := 1)).1 (t.ge trivial)), fun {a a'} u => (linear_dependence_of_minpoly_degree_bound _ (fun f => ⟨fun e => v3 f ((hk _).1
    ((map_aeval_int_1 _ _ f).trans e)), fun e => (map_aeval_int_1 _ _ f).symm.trans ((hk _).2 (v1 ▸ map_dvd _ e))⟩) homogeneous_relation_is_maximal v2 weierstrass_invariants_and_torsion_mem
    (D2 _ fun _ a => ⟨a.1, trivial⟩) (tez_100 _) (fun i => ?_) ((vanishing_of_monomial_relations _ _).1 a.2) ((vanishing_of_monomial_relations _ _).1 a'.2) ((exists_finite_eval_expansion m).1 u)).imp
      (exists_finite_eval_expansion m).2 (exists_finite_eval_expansion m).2⟩, n1, fun D' d => ?_⟩
  · have u := polynomial_bound_by_sixth_power i
    generalize D * m.z i = f at u
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact subset_adjoin ⟨none, u.symm⟩
    | algebraMap a =>
      exact (Subring.closure_le (t := (adjoin (algebraic_valuation_subring V ⊤) _).toSubring)).2 (by
        rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
        exacts [(adjoin (algebraic_valuation_subring V ⊤) _).algebraMap_mem ⟨c, u.1, trivial⟩, subset_adjoin (R := algebraic_valuation_subring V ⊤) ⟨some i, rfl⟩]) a.2
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  · rw [← power_growth_estimate_of_le_pow] at d
    exact ⟨fun t => n0 (weierstrass_invariants_and_torsion_mem 1 (one_mem _) (by rw [mul_one, ← d]; exact (exists_finite_eval_expansion m).1 t)), d ▸ polynomial_bound_by_sixth_power⟩

theorem exists_places_discriminant_bound {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {x : Fin (T.n + 1) → T.R} (hx : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (definable_formula_forall_of_reindex : AlgebraicIndependent Alg_100 x) (cubic_parameter_bound : ∀ i, IsIntegral (adjoin Alg_100 (range x)) (m.z i)) : ∃ D,
      T.ideal_tuple_condition ((minpoly (adjoin Alg_100 (range x)) (∑ i, s i • m.z i)).natDegree - 1) D ∧ ∀ K V p, m.Num_100 V K π s p →
      ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), IntegralValuations.ReductionCompatible r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ j b, bidegree_component_1 r j b → r.IsIntegralElem b →
        ∃ a : m.A V ⊤, T.ideal_tuple_condition ((minpoly (adjoin Alg_100 (range x)) (∑ i, s i • m.z i)).natDegree - 1 + j) a.1 ∧ r D' * b = r a := by
  subst hx
  have := IsIntegrallyClosed.of_equiv definable_formula_forall_of_reindex.aevalEquiv.toRingEquiv
  have hD := has_scaled_derivative_denominators.hom (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) (fun i => has_scaled_derivative_denominators.ideal_tuple_condition_sum _ _ fun j _ => has_scaled_derivative_denominators.ideal_tuple_int_mul (π i j) (m.map_zeta_ratio_inv_action j)) (∑ i, s i • m.z i)
    (has_scaled_derivative_denominators.ideal_tuple_condition_sum _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ has_scaled_derivative_denominators.ideal_tuple_int_mul (s j) (m.map_zeta_ratio_inv_action j)) (IsIntegral.sum _ fun i _ => (cubic_parameter_bound i).zsmul _)
  refine ⟨_, hD, fun K V p g κ _ r hr => ?_⟩
  obtain ⟨D', a, a', c⟩ := has_scaled_derivative_denominators.exi_113 (π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.coordinate_mem_of_irreducible_chart V j))
    ⟨_, sum_mem fun i _ => zsmul_mem (m.coordinate_mem_of_irreducible_chart V i) (s i)⟩ definable_formula_forall_of_reindex _ (fun S c z => Subring.closure_le.2 (by
      rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])) g.exists_injective_aeval_in_adjoin.2.1 (IsIntegral.sum _ fun i _ => (g.exists_injective_aeval_in_adjoin.2.1 i).zsmul _)
    g.exists_injective_aeval_in_adjoin.2.2 r hr
  exact ⟨D', a, a', fun j b u v => (c b v).elim (exists_graded_quotient_lift m V r hr _ D' (a ▸ hD) j b u)⟩

theorem exists_arithmetic_family (R : ℕ) (E : Finset T.R) (h : ∀ f ∈ E, lowering_eq_inv_smul_raising m R f) :
    ∃ A, ValuationLinearAlgebra.Ari_100 m A ∧ (∀ f ∈ E, f ∈ T.exists_base_coordinates_of_galois_stable_line A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card := by
  classical
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data using fun f : E => h f f.2
  have r : ∀ f a, a ∈ (Q f).roots.toFinset ↔ (Q f).eval a = 0 := fun f a =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (bracket_quadratic_form_le f).ne_zero)
  have fx : ∀ f (g : m.Γ) a, (Q f).eval a = 0 → (Q f).eval (T.ρ g a) = 0 := fun f g a u => by
    have e : (Q f).map (T.ρ g : T.R →+* T.R) = Q f := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans
      ((m.full _).2 ((eva_104 f i).elim fun P u => adjugate_entry_mem.2 ⟨P, u.2.symm⟩) g g.2)
    have := Polynomial.eval₂_at_apply (p := Q f) (T.ρ g : T.R →+* T.R) a
    rwa [← Polynomial.eval_map, e, u, map_zero] at this
  let act : ∀ f, MulAction m.Γ (Q f).roots.toFinset := fun f =>
    { smul g a := ⟨T.ρ g a, (r f _).2 (fx f g _ ((r f _).1 a.2))⟩
      one_smul a := Subtype.ext (DFunLike.congr_fun (map_one T.ρ) a.1)
      mul_smul g g' a := Subtype.ext (rho_mul_apply g.1 g'.1 a.1) }
  let φ := Pi.monoidHom fun f => MulAction.toPermHom m.Γ (Q f).roots.toFinset
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ : ∃ C ∈ T.Op, C ≤ m.Γ ∧ ∀ a ∈ Finset.univ.biUnion fun f => (Q f).roots.toFinset, a ∈ T.exists_base_coordinates_of_galois_stable_line C := by
    generalize (Finset.univ.biUnion fun f => (Q f).roots.toFinset) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, m.op.1, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := ih
      obtain ⟨C', d1, d2⟩ := T.exists_finite_valuation_neighborhood a
      exact ⟨C ⊓ C', (T.up C c1).2.1 _ d1, inf_le_left.trans c2, (Finset.forall_mem_insert _ _ _).2
        ⟨fun g u => d2 g u.2, fun a v g u => curve_point_vanishing_of_fiber_hypotheses a v g u.1⟩⟩
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up C c1).1 _ fun g u => ⟨⟨g, c2 u⟩, funext fun f => Equiv.ext fun a => Subtype.ext
    (curve_point_vanishing_of_fiber_hypotheses a.1 (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, a.2⟩) g u), rfl⟩, Subgroup.map_subtype_le _, k.symm ▸ inferInstance⟩, ?_, ?_⟩
  · rintro f u _ ⟨g, v, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun v ⟨f, u⟩) ⟨f, (r ⟨f, u⟩ f).2 (definable_exists_finite_coefficient_data ⟨f, u⟩)⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker, ← Fintype.card_coe E, ← Finset.card_univ, ← Finset.prod_const]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_pi.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun f _ => ?_))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (definable_formula_exists_arrays f)))

theorem norm_kronecker_eq_mul : multivariate_polynomial_condition_14 := fun _ m => exists_arithmetic_family m

theorem field_valuation_of_local_height {F : ℕ → ℕ} (g : GradedFractionGenerators F) (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension F) (eigenvalue_power_valuation : bounded_minpoly_derivative_multiplier F) (h_arg_9841 : integral_generators_polynomial_condition F) (flt : intermediate_field_valuation_bound F) (local_height_condition_holds_1 : parametrization_local_height_condition F) : intermediate_field_valuation_condition_14 (mem_succ_of_bounded_iteration F) := by
  classical
  intro T m R ms
  obtain ⟨π, x, s, ⟨x0, hx, deformed_anticommutator, cubic_parameter_bound⟩, hs⟩ := eigenvalue_power_valuation T m R ms.1
  obtain ⟨exists_bounded_integer_kernel_generators, -, ⟨x₀, r₀⟩, -⟩ := exists_injective_aeval_in_adjoin T m R ms.1
  obtain ⟨o, n, -, n', -⟩ := id ms.1
  have ch := g.exi_103 o
  have definable_vector_combination : ∀ {a}, R ≤ a → ContainsSpecialLinear_1 a := fun l => o.trans l
  replace n' : T.n + 1 ≤ F R := (NumberFieldPolynomials_5.ad (j := 0) o n' (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations o (by omega))).trans g.image_mem_of_dual_frames
  have sf : ∀ {c : m.κ → ℤ}, (∀ i, |c i| ≤ F R) → lowering_eq_inv_smul_raising m (F (F R)) (∑ i, c i • m.z i) := fun h =>
    (lowering_bound_of_bounded_linear_combination m (definable_vector_combination ch.2.1) (by omega) h).up g.image_mem_of_dual_frames
  choose q hq using fun a : Option m.κ => h_arg_9841 T m (F (F R)) ms.1.up x (a.elim (∑ i, s i • m.z i) m.z)
    (fun b => by rw [hx, matrix_vector_perturbation_expansion]; exact sf (x0 b)) deformed_anticommutator cubic_parameter_bound (by
      rcases a with _ | i
      · exact sf fun i => (hs i).1
      · simpa [Pi.single_apply] using sf (c := Pi.single i 1) fun j => by
          rw [Pi.single_apply, abs_le]
          split_ifs <;> omega)
  obtain ⟨D, d1, d2⟩ := exists_places_discriminant_bound m (s := s) hx deformed_anticommutator cubic_parameter_bound
  refine ⟨π, s, _, D, ?_, d1, fun b l => ?_⟩
  · have := (hq none).2.2.1
    have := (congrArg Polynomial.natDegree (exists_map_of_cone_preserving (y := ∑ i, s i • m.z i) deformed_anticommutator (hq none).1 (hq none).2.1 (hq none).2.2.2.2 rfl).1).ge.trans
      Polynomial.natDegree_map_le
    omega
  have transform_generated_degree : LieDirectSumDecomposition (algebraic_valuation_subring ⊤ (exists_germ_in_orbit b)) m.z := derivative_transformed_section exists_bounded_integer_kernel_generators fun P u d => ⟨trivial, dependence_mono (PolynomialMethods.K.P.dependent_map (algebraMap Alg_100 ℂ) (u.1.2 d))⟩
  refine ⟨transfer_definable_iff_from_distinguished_model m transform_generated_degree inferInstance, fun p hp t V v => ?_⟩
  have t' : F b < p := (g.homogeneous_relation_matrix 1).trans_lt t
  have := g.m768693 b
  suffices G : m.Num_100 V (exists_germ_in_orbit b) π s p from ⟨G, d2 _ V p G⟩
  obtain ⟨cont_diff_at_smul_fderiv_apply, gen, exists_unique_adic_variable_lift⟩ := PolynomialEvaluation_5.lie_word_functional_of_index_bounds g exists_injective_aeval_in_adjoin flt ms p hp (show F (F (F R)) < p by omega) V v (exists_germ_in_orbit b) (valuation_interval_bound (show F (F R) ≤ b by omega))
  have ok := PolynomialEvaluation_5.projective_chart_valuation_estimate flt (b := F (F (F (F R)))) (definable_vector_combination (by omega)) (g.m768693 _) p hp (by omega) V v
  obtain ⟨ν, _, γ, c, u, e⟩ := PolynomialEvaluation_5.exists_finite_bihomogeneous_relations (b := F R) fun P : MvPolynomial m.κ Alg_100 => aeval m.z P = 0
  rw [← exists_bounded_integer_kernel_generators] at e
  replace c : 1 + card ν ≤ F (F R) := (NumberFieldPolynomials_5.ad (definable_vector_combination ch.2.1) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (definable_vector_combination ch.2.1) (by omega)) (c.trans (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (definable_vector_combination ch.2.1)
    (NumberFieldPolynomials_5.ad (j := 0) (definable_vector_combination ch.2.1) le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (definable_vector_combination ch.2.1) (by omega))) (NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega))))).trans g.image_mem_of_dual_frames
  choose γ' e' using fun l => lift fun a => (ok ⊤ le_top).al _ (is_dependent_over_set_mono_1 ((u l).1.2 a) (by omega))
  have exists_bounded_eliminant_of_invariant_family := r₀.field_range_le_of_ratios_generate p hp (by omega) V v
  have z : ((F R : ℕ) : ℤ) ≤ F (F (F R)) := by omega
  obtain ⟨p1, p2⟩ := g_of_lefschetz_and_symmetric_operators m (fun _ => PolynomialEvaluation_5.val) (B := F (F (F R))) (definable_vector_combination (by omega)) (by omega) (by omega)
    (Option.rec ⟨s, fun i => (hs i).1.trans z, rfl⟩ fun a => ⟨π a, fun i => (x0 a i).trans z, (congrFun hx a).trans (matrix_vector_perturbation_expansion m π a)⟩)
    deformed_anticommutator (fun i => (hs i).2) q hq transform_generated_degree (g.le _) (ok _ valuation_interval_bound).al
    (fun σ ν _ _ M a b c x d e => ((ok ⊤ le_top).flt σ Unit ν (fun _ => M) a b (fun _ => c) x (fun _ => d) fun _ => e).imp
      fun _ h => h ())
    (fun P u' c' a w => by
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (ok ⊤ le_top).polynomial_expression_bound_map_of_monomials (by omega) (fun l => (e' l).symm ▸ closed_projective_embedding_mono (u l).1 (by omega)) ((funext e').symm ▸ e)
        (μ := Unit) (ρ := Unit) (fun _ _ => P) (by rw [Fintype.card_unit, one_mul]; omega) (by omega) (fun _ _ => u')
        (x := fun _ => c') (fun _ => a) fun _ => by simpa using w
      exact ⟨y (), mixed_anticommutator_eq_scaled_delta (), by simpa using y2 ()⟩) exists_bounded_eliminant_of_invariant_family
  subst hx
  exact ⟨⟨v, ((local_height_condition_holds_1 b (definable_vector_combination (by omega))).1 p hp t' V v v).1⟩, p1, cont_diff_at_smul_fderiv_apply, gen, ⟨x₀, exists_bounded_eliminant_of_invariant_family⟩, exists_unique_adic_variable_lift, exists_fraction_of_adjoin_eq m transform_generated_degree, deformed_anticommutator, p2⟩
end PolynomialMethods.M.PolynomialAlgebras
