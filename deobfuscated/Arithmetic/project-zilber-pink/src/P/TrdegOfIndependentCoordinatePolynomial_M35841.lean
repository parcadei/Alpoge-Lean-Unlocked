import P.EtaleSolutionProductRatio_M29972
import P.IsTranscendenceBasisSumElim_M65531
import P.DifferentialGeneratingSystem_M13960
import P.LocalValuationHypothesis_M41000

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Z.polynomial_ideal_degree_condition
open Matrix MvPolynomial Function Filter Topology
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma exists_independent_derivation_approximation {κ : Type} [Finite κ] (e : κ → K) (I : Fin s → κ) (h : AlgebraicIndependent ℚ (e ∘ I)) :
    ∃ δ : Fin s → Derivation ℚ K K, RationalBoxApproximation δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) := by
  classical
  choose δ hδ using fun a => is_admissible_matrix.K.exists_derivation_of_algebraic_independence ℚ K _ _ h ((1 : Matrix (Fin s) (Fin s) K) a)
  exact ⟨δ, (Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
lemma WittCoordinateLift.compare_compatible_matrix_images {F : Type} [Field F] [CharZero F] {y : L → F} (h : WittCoordinateLift y) (a b c : L) (k e m : ℕ) :
    ev y (a.1 ^ k * b.1 ^ e * c.1 ^ m) = y a ^ k * y b ^ e * y c ^ m := by
  have := h.cont_diff_and_polynomial_of_linear_generators (X a ^ k * X b ^ e * X c ^ m)
  rwa [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, aeval_X,
    aeval_X, aeval_X] at this
variable [Fintype L] {ι : Type} [Fintype ι] (j : K →+* ℂ)
lemma polynomial_absolute_value_bound_1 (p1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (bounded_relation_complexity_of_section_coordinate : global_valuation_condition_4) (ib : number_field_valuation_hypothesis_1) (S : RationalBoxApproximation δ L₀ w) (hL : iterated_ratio_closure δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (symmetric_shear_conjugation : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ polynomial_relation_ideal Alg_100 fun a : L => j a, ∃ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ upper_half_plane_quadruple (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (elliptic_quotient_parameter y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ elliptic_quotient_parameter y (x₁ a) ≤ B) →
        ‖f y‖ * elliptic_quotient_parameter y (u c) ^ k * elliptic_quotient_parameter y (transform_bivariate δ x₁) ^ e ≤ C * B ^ e' * elliptic_quotient_parameter y (transform_bivariate δ x) ^ a) :
    ∃ A ∉ polynomial_relation_ideal Alg_100 fun a : L => j a, ∃ b ∉ polynomial_relation_ideal Alg_100 fun a : L => j a,
      (∀ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y b ≠ 0 → ‖eval y A / eval y b‖ ≤ C * (1 + ‖y‖) ^ (e' + a)) ∧
      ∀ (R : Set L) (x x₁ : Fin s → L) c (p q : L), AffineRelationSystem δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) → p.1 = transform_bivariate δ (x₁ ·) →
        q.1 = (transform_bivariate δ (x ·))⁻¹ → ∃ Q, PolynomialMethods.Z.CompatibleRingLift (fun a : L => j a) (A * (X (u c) ^ k * X p ^ e * X q ^ a)) b R Q := by
  classical
  have pr := (p1 L Alg_100 fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ iterated_ratio_closure δ L₀ (n + 1), q ∈ BoundedProductRing L := fun q c => mem_generated_algebra_iff_aeval (hL c)
  have le : ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, ∀ q ∈ L, elliptic_quotient_parameter y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((specialize_of_kernel_inclusion j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  have transfer_invariant_valuation_predicate : ∀ y ∈ upper_half_plane_quadruple fun a : L => j a, eval y g ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ (e' + a) := fun y hy g1 => by
    obtain ⟨x, t, norm_sq_mul_pow_le_sum_of_squares⟩ := (H y hy g1).2
    have V := (specialize_of_kernel_inclusion j hy).eigenvalue_valuation_eq_of_integral_left_mul (NormedField.toAbsoluteValue ℂ)
    have := norm_sq_mul_pow_le_sum_of_squares c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.tendsto_of_flat_valuation_transfer, show elliptic_quotient_parameter y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.derivation_of_witt_relations fun a => (t.1 a).1))) a)
      (by positivity))
  obtain ⟨A, b, exi_122, hb⟩ := bounded_relation_complexity_of_section_coordinate L _ g f (e' + a) C pr (not_mem_relation_ideal_of_eval_ne_zero constraint_entry_diag symmetric_shear_conjugation) fun y hy g1 => ⟨transfer_invariant_valuation_predicate y hy g1, (H y hy g1).1⟩
  refine ⟨A, ?_, b, exi_122, fun y hy evr_100 => (hb y hy evr_100).2 ▸ transfer_invariant_valuation_predicate y hy (hb y hy evr_100).1, fun R x' x₁ c p q o hp hq =>
    ib L _ _ b R pr exi_122 fun B => ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy evr_100 hB => ?_⟩⟩
  · obtain ⟨y, hy, evr_100, f1⟩ := nz b exi_122
    exact not_mem_relation_ideal_of_eval_ne_zero hy fun c => f1 (by rw [(hb y hy evr_100).2, c, zero_div])
  obtain ⟨x, exists_nonarchimedean_product_approximation, norm_sq_mul_pow_le_sum_of_squares⟩ := (H y hy (hb y hy evr_100).1).2
  have pt := specialize_of_kernel_inclusion j hy
  have V := pt.eigenvalue_valuation_eq_of_integral_left_mul (NormedField.toAbsoluteValue ℂ)
  have hB' : ∀ q ∈ Subtype.val '' R, elliptic_quotient_parameter y q ≤ max 1 B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg norm (pt.val q)).trans_le ((hB q hq).trans (le_max_right _ _))
  obtain ⟨f1, f2⟩ := S.valuation_transform_split V r1 (fun a => x a ∉ Subtype.val '' R) fun a => (exists_nonarchimedean_product_approximation.1 a).1
  have map_ring_bifiltration_exp_mul_exp := hB' _ (o.homogeneous_relation_matrix _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, o.sg _ (exists_nonarchimedean_product_approximation.1 a).1 c]⟩)
  rw [div_eq_mul_inv, show elliptic_quotient_parameter y _ = _ from V.mul _ (r1 _ (S.derivation_of_witt_relations f1)) _ (r1 _ (S.inv' _ _ (S.derivation_of_witt_relations fun a => (o.m a).1)))] at map_ring_bifiltration_exp_mul_exp
  have lie_bracket_matrix_intertwine := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
    (fun a _ => by split_ifs <;> positivity) fun a _ => by
      split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (exists_nonarchimedean_product_approximation.1 a).2]))) (V.nn _)).trans map_ring_bifiltration_exp_mul_exp
  rw [map_mul, mul_div_right_comm, ← (hb y hy evr_100).2]
  simp only [map_mul, map_pow, eval_X, norm_mul, norm_pow, ← mul_assoc]
  rw [← pt.val p, ← pt.val q, ← pt.val (u c), hp, hq]
  refine (mul_le_mul_of_nonneg_right (norm_sq_mul_pow_le_sum_of_squares c _ _ (le_max_left 1 B) fun a => ⟨(o.m a).2.1, hB' _ (o.m a).2.2⟩)
    (pow_nonneg (norm_nonneg _) a)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (norm_nonneg _)) lie_bracket_matrix_intertwine a) (by positivity)
end finite_scale_index.Z.polynomial_ideal_degree_condition

namespace PolynomialMethods.Z.MatrixPolynomialBounds
open finite_scale_index finite_scale_index.Z finite_scale_index.H MvPolynomial
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
variable {κ σ : Type} {η : κ → ℂ} {R : ℕ}
theorem trdeg_of_independent_coordinate_polynomials [Finite κ] (pr : (polynomial_relation_ideal Alg_100 η).IsPrime) {a b a' b' : MvPolynomial κ ℂ} {S Q} (n : b ∉ polynomial_relation_ideal Alg_100 η)
    (e : a * b' - a' * b ∈ polynomial_relation_ideal Alg_100 η) (h : CompatibleRingLift η a b S Q) : CompatibleRingLift η a' b' S Q := by
  refine ⟨h.1, fun y hy evr_100 => ?_⟩
  obtain ⟨W, N, k⟩ : ∃ (W : MvPolynomial κ ℂ) (N : ℕ), ∀ x : κ → ℂ, eval x b' ≠ 0 →
      eval x W = eval x b' ^ N * Q.eval₂ (eval fun j : S => x j) (eval x a' / eval x b') := by
    refine ⟨((Q.map (rename Subtype.val).toRingHom).scaleRoots b').eval a', (Q.map (rename Subtype.val).toRingHom).natDegree, fun x u => ?_⟩
    have := Polynomial.scaleRoots_eval₂_mul (p := Q.map (rename (Subtype.val : S → κ)).toRingHom) (eval x) (eval x a' / eval x b') b'
    rw [mul_div_cancel₀ _ u, Polynomial.eval₂_hom, Polynomial.eval₂_map] at this
    exact this.trans (congrArg (_ * Q.eval₂ · _) (RingHom.ext fun P => eval_rename _ _ P))
  have m : b * (b' * W) ∈ polynomial_relation_ideal Alg_100 η := by
    rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.2 fun x hx => show eval x _ = 0 from by_contra fun c => ?_
    rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero, not_or, not_or] at c
    have v : eval x (a * b' - a' * b) = 0 := hx _ e
    rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff c.1 c.2.1] at v
    exact c.2.2 (by rw [k x c.2.1, ← v, h.2 x hx c.1, mul_zero])
  have v : eval y (b' * W) = 0 := hy _ ((pr.mem_or_mem m).resolve_left n)
  rw [map_mul, k y evr_100] at v
  exact (mul_eq_zero.1 ((mul_eq_zero.1 v).resolve_left evr_100)).resolve_left (pow_ne_zero _ evr_100)
theorem eval_jacobian_minor (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (map (algebraMap ℤ ℂ) P) = aeval x P := eval_map _ _ _
theorem zero_free_polydisc_of_coeff_dependent {P : MvPolynomial σ ℤ} (h : ZeroFreePolydisc R P) : ZeroFreePolydisc R (map (algebraMap ℤ ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) h.1, fun m => by rw [coeff_map]; exact K.P.dependent_map _ (h.2 m)⟩
theorem rational_box_approximation_of_definable_1 {k : Equ_100} (x : σ → k) (P : MvPolynomial σ ℤ) : ((aeval x P : k) : ℂ) = aeval (fun i => (x i : ℂ)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
attribute [local irreducible] A
variable (b : ContainsSpecialLinear_1 R)
include b
theorem exists_exponential_counting_parameters {m i e s t E : ℕ} (l : m + i + e ≤ R) (l' : s ≤ R) (hE : E = 3 ^ i * e) (ht : t = 2 * E * s + s + 1) :
    t * i + 1 + (2 * s * E + (m * t + E)) + (t + E + (m * t + E)) ≤ A 1 R := by
  subst ht hE
  have : K.ScaleDominates (K.det_102 b) m 0 := ⟨show m ≤ R by omega⟩
  have : K.ScaleDominates (K.det_102 b) i 0 := ⟨show i ≤ R by omega⟩
  have : K.ScaleDominates (K.det_102 b) e 0 := ⟨show e ≤ R by omega⟩
  have : K.ScaleDominates (K.det_102 b) s 0 := ⟨l'⟩
  exact K.bound_of_contains_special_linear b _
theorem exists_admissible_scale_index : R + R + R + R ≤ A 1 R := K.bound_of_contains_special_linear b _
variable [Fintype σ]
theorem scalar_tower_polynomial_comparison (n : Fintype.card σ ≤ R) {p : Set σ × σ × σ × σ → Prop} [Fintype {u // p u}] : Fintype.card {u // p u} ≤ A 1 R := by
  classical
  have : K.ScaleDominates (K.det_102 b) (Fintype.card σ) 0 := ⟨n⟩
  refine (Fintype.card_subtype_le p).trans ?_
  simp only [Fintype.card_prod, Fintype.card_set]
  exact K.bound_of_contains_special_linear b _
variable (s1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring)
include s1
theorem zero_free_polydisc_of_embedding {P : MvPolynomial σ ℤ} {D B : ℕ} (h : ClosedProjectiveEmbedding P D B) (d : D ≤ R) (l : B ≤ R) : ZeroFreePolydisc R (map (algebraMap ℤ ℂ) P) :=
  zero_free_polydisc_of_coeff_dependent ⟨(s1 σ P D B h).1.trans d, fun m => AckermannBounds_1.exists_int_eq_coordinate (K := ℤ) (c := P.coeff m)
    (by exact_mod_cast ((s1 σ P D B h).2 m).trans (Nat.cast_le.2 l)) (K.P.exists_rescaled_parameter_bounds b)⟩
theorem zero_free_polydisc_monomial_1 (x y z : σ) {i j k : ℕ} (l : i + j + k ≤ R) : ZeroFreePolydisc R (X x ^ i * X y ^ j * X z ^ k : MvPolynomial σ ℂ) := by
  have := zero_free_polydisc_of_embedding b s1 (P := X x ^ i * X y ^ j * X z ^ k) (B := 1) (fun t ρ p u => by
    have : 0 ≤ ρ := zero_le_one.trans p
    simp only [map_mul, map_pow, aeval_X, norm_mul, norm_pow, pow_add, Nat.cast_one, one_mul]
    gcongr <;> exact u _) l (K.P.exists_rescaled_parameter_bounds b)
  simpa only [map_mul, map_pow, map_X] using this
theorem zero_free_rename_pderiv (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.scalar_extension_condition_1.finite_place_chordal_distance_properties) {Q : MvPolynomial κ ℤ} (h : ClosedProjectiveEmbedding Q R (2 ^ R)) (f : κ → σ) (c : κ) :
    ZeroFreePolydisc (A 1 R) (map (algebraMap ℤ ℂ) (rename f (pderiv c Q))) :=
  zero_free_polydisc_of_embedding (scale_estimate_of_bounds b (le_expanded_bound_of_level_le 1 R)) s1 (B := 2 ^ R * 2 ^ R) (fun t ρ p u => by
    rw [aeval_rename]; push_cast; exact (mul_vec_eq_zero_of_det_ne_zero _ _ _ _ c).1 h _ ρ p fun i => u _) (le_expanded_bound_of_level_le 1 R) (K.bound_of_contains_special_linear b _)
end PolynomialMethods.Z.MatrixPolynomialBounds

namespace PolynomialMethods.Z.MatrixPolynomialBounds
open finite_scale_index finite_scale_index.Z finite_scale_index.H Matrix MvPolynomial
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding Indep)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
open Height (logHeight logHeight₁)
open polynomial_ideal_degree_condition (RationalBoxApproximation iterated_ratio_closure transform_bivariate trace_ad_mul_ad_eq_dot_product)
attribute [local irreducible] A
theorem top (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (admissible_polynomial_family_estimate : local_valuation_hypothesis_2) {k : Equ_100} [NumberField k] {ι : Type} [Fintype ι] {s n R t E a m : ℕ}
    {δ : Fin s → Derivation ℚ ℂ ℂ} {L L₀ : Set ℂ} [Fintype L] {I : Fin s → L} (S : RationalBoxApproximation δ L₀ (Subtype.val ∘ I)) (hL : iterated_ratio_closure δ L₀ (n + 1) ⊆ L)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) {Y : L → k} (hx : (fun q => (Y q : ℂ)) ∈ upper_half_plane_quadruple fun a : L => RingHom.id ℂ a)
    (hI : ∀ a, I a ∈ Set.range u) {Q : L → MvPolynomial (Option (Fin s)) ℤ} (hQ : ∀ q, ClosedProjectiveEmbedding (Q q) R (2 ^ R) ∧
      aeval (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q) = 0 ∧ aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv none (Q q)) ≠ 0)
    {z : k} (z0 : z ≠ 0) (ht : t = 2 * E * s + s + 1) (b : ContainsSpecialLinear_1 R) (l : s + Fintype.card L + a + m ≤ R) (ind : Indep (Y ∘ I) (A 4 R))
    (H : ∀ (v : AbsoluteValue k ℝ) (τ : ℝ), 0 ≤ τ → (∀ p q, v (p + q) ≤ Real.exp τ * max (v p) (v q)) → ∀ (x x₁ : Fin s → L) c (p q : L),
      polynomial_ideal_degree_condition.AffineRelationSystem δ L₀ n (Subtype.val '' {q | v (Y q) ≤ 1}) (x ·) (x₁ ·) → p.1 = transform_bivariate δ (x₁ ·) → q.1 = (transform_bivariate δ (x ·))⁻¹ →
        v (z * (Y (u c) ^ t * Y p ^ E * Y q ^ a)) ≤ Real.exp (m * τ)) :
    complex_vector_height (fun c => (Y (u c) : ℂ)) ≤ A 4 R * (field_height_constant k + finrank ℚ k) := by
  classical
  have pt : polynomial_ideal_degree_condition.WittCoordinateLift Y := fun P hP => k.val.injective ((is_admissible_matrix.galois_equivariant_correspondence_growth.polynomial_intertwine_of_linear k.val Y P).symm.trans (polynomial_ideal_degree_condition.specialize_of_kernel_inclusion (RingHom.id ℂ) hx P hP))
  have sum_imaginary_smul_eq : ∀ P : MvPolynomial L ℤ, aeval Subtype.val P = 0 → aeval Y P = 0 := fun P e => Subtype.ext ((rational_box_approximation_of_definable_1 Y P).trans (aeval_eq_zero_of_relation hx P e))
  let D : Option (Fin s) → L → k := fun c q => aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv c (Q q))
  have de : ∀ c (q : L), q.1 ∈ iterated_ratio_closure δ L₀ n → polynomial_ideal_degree_condition.ev Y (δ c q) = -D (some c) q / D none q := fun c q h => by
    have := sum_imaginary_smul_eq (X ⟨_, hL (S.differential_pair_mem h c)⟩ * rename (fun o : Option _ => o.elim q I) (pderiv none (Q q)) +
      rename (fun o : Option _ => o.elim q I) (pderiv (some c) (Q q))) (by
        have := AnalyticPolynomialBounds.value_direct_sum_ge_log_card (d := δ c) (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q)
        have e : ∀ b, δ c ((Subtype.val ∘ I) b) = if c = b then 1 else 0 := fun b => (congrFun₂ S.dual c b).trans one_apply
        rw [(hQ q).2.1, map_zero, Fintype.sum_option] at this
        simp only [Option.elim_some, Option.elim_none, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        rw [map_add, map_mul, aeval_rename_option_1, aeval_rename_option_1, aeval_X, mul_comm]; exact this.symm)
    rw [map_add, map_mul, aeval_rename_option_1, aeval_rename_option_1, aeval_X] at this
    exact (pt.val ⟨_, hL (S.differential_pair_mem h c)⟩).trans (eq_div_of_mul_eq (hQ q).2.2 (eq_neg_of_add_eq_zero_left this))
  let x : ∀ b, trace_ad_mul_ad_eq_dot_product ι (s := s) b → k := Option.rec (fun c => Y (u c)) fun b => ![b.elim z fun a => Y (I a), b.elim z fun _ => 1]
  have mixed_anticommutator_eq_scaled_delta : Y (u c₀) = 1 := by rw [← pt.val, u0]; simpa using pt.cont_diff_and_polynomial_of_linear_generators 1
  have definable_bounded_exists : ∀ b, x b ≠ 0 := by
    rintro (_ | _ | a) c
    exacts [one_ne_zero (mixed_anticommutator_eq_scaled_delta.symm.trans (congrFun c c₀)), z0 (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := admissible_polynomial_family_estimate k s R a m L _ (trace_ad_mul_ad_eq_dot_product ι) (Y ∘ I) Y (fun c q => -D (some c) q / D none q) Q x
    (fun b => b.elim t fun b => b.elim 1 fun _ => -(2 * E)) b l
    (fun q => ⟨(hQ q).1, (aeval_rename_option_1 Y q _).symm.trans (sum_imaginary_smul_eq _ ((aeval_rename_option_1 _ q _).trans (hQ q).2.1)), (hQ q).2.2, fun c =>
      (congrArg (· + _) (div_mul_cancel₀ _ (hQ q).2.2)).trans (neg_add_cancel _)⟩) ind definable_bounded_exists fun v τ t0 wed_100 => by
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := polynomial_ideal_degree_condition.coordinate_lift_absolute_bound S hL pt u u0 v z0 (E := m * τ) (t := t) (e := E) (a := a) (r := 1) fun y y₁ c o => by
        have := H v τ t0 wed_100 y y₁ c ⟨_, hL (S.derivation_of_witt_relations fun a => polynomial_ideal_degree_condition.mono (Nat.zero_le _) (o.m a).2.1)⟩
          ⟨_, hL (S.inv' _ _ (S.derivation_of_witt_relations fun a => (o.m a).1))⟩ o rfl rfl
        rw [← pt.compare_compatible_matrix_images] at this
        rwa [pow_one]
      have e : polynomial_ideal_degree_condition.ev Y (transform_bivariate δ (y ·)) = (of fun a b => -D (some a) (y b) / D none (y b)).det :=
        (pt.det fun a b => polynomial_ideal_degree_condition.mem_generated_algebra_iff_aeval (hL (S.differential_pair_mem (mixed_anticommutator_eq_scaled_delta b).1 a))).trans (congrArg det (Matrix.ext fun a b => de a _ (mixed_anticommutator_eq_scaled_delta b).1))
      have map_zeta_ratio_inv_action : ∀ b, Real.posLog (v (Y (y b))) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (mixed_anticommutator_eq_scaled_delta b).2)
      have s1 : ∀ b, ⨆ c, v (x (some b) c) = _ := fun b => polynomial_ideal_degree_condition.valuation_comap_specialization v _ _
      refine ⟨y, e ▸ y2, ?_⟩
      simp only [e, Function.comp_apply, pt.val, Nat.cast_one, one_mul, mul_one] at h_le_4472
      simp only [Fintype.sum_option, s1, map_zeta_ratio_inv_action, Option.elim_some, Option.elim_none, max_self, map_one, mul_zero, Finset.sum_const_zero, sub_zero]
      push_cast
      rw [one_mul]
      exact h_le_4472
  have a1 := Height.logHeight_nonneg (x (some none))
  have a2 : ∀ a, logHeight (x (some (some a))) ≤ logHeight (x none) := fun a => by
    obtain ⟨c, hc⟩ := hI a
    exact (congrArg (logHeight (ι := Fin 2)) (funext (Fin.forall_fin_two.2 ⟨congrArg Y hc.symm, mixed_anticommutator_eq_scaled_delta.symm⟩))).trans_le
      (Height.logHeight_comp_le ![c, c₀] fun c => Y (u c))
  have a3 : ∑ a, logHeight (x (some (some a))) ≤ s * logHeight (x none) :=
    (Finset.sum_le_card_nsmul _ _ _ fun a _ => a2 a).trans_eq (by simp)
  have le_one_sub_inv_mul : ∑ c, logHeight₁ ((Y ∘ I) c) = ∑ a, logHeight (x (some (some a))) :=
    Finset.sum_congr rfl fun a _ => Height.logHeight₁_eq_logHeight _
  rw [le_one_sub_inv_mul, ht] at key
  simp only [Fintype.sum_option, Option.elim_some, Option.elim_none, ← Finset.mul_sum] at key
  push_cast at key
  refine (is_admissible_matrix.galois_equivariant_correspondence_growth.complex_height_eq_normalized_height h0 (definable_bounded_exists none)).trans_le ((div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2 ?_)
  linarith [mul_le_mul_of_nonneg_left a3 E.cast_nonneg]
end PolynomialMethods.Z.MatrixPolynomialBounds
