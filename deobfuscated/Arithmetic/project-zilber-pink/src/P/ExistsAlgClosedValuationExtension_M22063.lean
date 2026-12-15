import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.NotCountableImageBall_M88619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
section
variable {X a b : ℝ} {e f : ℕ} (x : 2 ≤ X)
include x
theorem abs_add_abs_le_pow_succ (p : a ≤ X ^ e) (q : b ≤ X ^ f) : a + b ≤ X ^ (e + f + 1) := by
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_right e f)
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_left f e)
  rw [pow_succ]; nlinarith [pow_pos (two_pos.trans_le x) (e + f)]
theorem mul_le_pow_add_of_le (p : a ≤ X ^ e) (q : b ≤ X ^ f) (o : 0 ≤ b := by positivity) : a * b ≤ X ^ (e + f) :=
  pow_add X e f ▸ mul_le_mul p q o (pow_pos (two_pos.trans_le x) e).le
theorem nat_cast_le_self_indexed_pow (c : ℕ) : (c : ℝ) ≤ X ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le x c)
omit x in
theorem pow_bound_of_le (p : a ≤ X ^ e) (k : ℕ) (o : 0 ≤ a := by positivity) : a ^ k ≤ X ^ (e * k) := pow_mul X e k ▸ pow_le_pow_left₀ o p k
end
theorem galois_weight_support_bound {G β : Type} [Group G] [Finite β] (H : Subgroup G) (f : G → β) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ Nat.card β := by
  have i : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective _ i⟩
theorem card_matrix_zmod_1 (n N : ℕ) : Nat.card (transform_compatible n (ZMod N)) = N ^ n ^ 2 := (Nat.card_congr of.symm).trans (by simp [Nat.card_fun, ← pow_mul, pow_two])
theorem exists_max_on_nonempty_of_bounded {α : Type} {S : Set α} (f : α → ℕ) {n : ℕ} (h : ∀ a, f a ≤ n) (o : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a :=
  have b : BddAbove (f '' S) := ⟨n, by rintro _ ⟨a, -, rfl⟩; exact h a⟩
  let ⟨a, p, e⟩ := Nat.sSup_mem (o.image f) b; ⟨a, p, fun c q => (le_csSup b ⟨c, q, rfl⟩).trans_eq e.symm⟩
theorem conjugate_period_lattice_iff_local {n N : ℕ} (o : 0 < N) {A B : transform_compatible n ℤ} :
    ConjugatePeriodLattice N A B ↔ ∀ (l : ℕ) [Fact l.Prime], recursive_degree_bound_1 ‖(N : ℚ_[l])‖ (complex_linear_map_of_rational (l := l) (pairing_condition_of_abs_det_le A) - complex_linear_map_of_rational (pairing_condition_of_abs_det_le B)) := by
  have e : ∀ (l : ℕ) [Fact l.Prime], complex_linear_map_of_rational (l := l) (pairing_condition_of_abs_det_le A) - complex_linear_map_of_rational (pairing_condition_of_abs_det_le B) = (pairing_condition_of_abs_det_le (A - B)).map (Rat.castHom _) := fun l _ =>
    Matrix.ext fun i j => by simp [complex_linear_map_of_rational, pairing_condition_of_abs_det_le]
  have := local_bounds_iff_integral_multiple (A := pairing_condition_of_abs_det_le (A - B)) N (by positivity) (r := fun l => ‖(N : ℚ_[l])‖) fun l => by simp
  refine ⟨fun h l p => ?_, fun h i j => ?_⟩
  · choose c h using h
    rw [e]; exact this.2 ⟨of c, Matrix.ext fun i j => by simp [pairing_condition_of_abs_det_le, h]⟩ ⟨l, p.out⟩
  · obtain ⟨c, h⟩ := this.1 fun l => by rw [← e]; exact h l
    exact ⟨c i j, by exact_mod_cast (show (N : ℚ) * (c i j : ℚ) = ((A - B) i j : ℤ) from congrFun₂ h i j).symm⟩
theorem mem_stabilizer_iff_1 {k : Equ_100} {σ : InvariantTensorStabilizer} : σ ∈ BoundedAnalyticChart k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
theorem bounded_analytic_chart_antitone {k k' : Equ_100} (h : k ≤ k') : BoundedAnalyticChart k' ≤ BoundedAnalyticChart k := fixingSubgroup_antitone _ _ h
theorem exists_extension_matrix_data (k : Equ_100) [FiniteDimensional ℚ k] : NumberField k := ⟨⟩
section
variable {k : Equ_100} {A B : Subgroup (BoundedAnalyticChart k)} {r r' : ℕ}
def NumberFieldGenerationBounds (A : Subgroup (BoundedAnalyticChart k)) : Prop := ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ ∀ σ : BoundedAnalyticChart k, σ.1 ∈ BoundedAnalyticChart k' → σ ∈ A
def action_order_condition (r : ℕ) (A : Subgroup (BoundedAnalyticChart k)) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : BoundedAnalyticChart k), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → SiegelGeometry.weighted_degree_sequence_condition.preserves_tagged_data O σ.1 → σ ∈ A
theorem NumberFieldGenerationBounds.log_quadratic_bound (a : NumberFieldGenerationBounds A) (b : NumberFieldGenerationBounds B) : NumberFieldGenerationBounds (A ⊓ B) := by
  obtain ⟨⟨k₁, _, a⟩, k₂, _, b⟩ := And.intro a b
  exact ⟨k₁ ⊔ k₂, inferInstance, fun σ h => ⟨a σ (bounded_analytic_chart_antitone le_sup_left h), b σ (bounded_analytic_chart_antitone le_sup_right h)⟩⟩
theorem NumberFieldGenerationBounds.mono (a : NumberFieldGenerationBounds A) (h : A ≤ B) : NumberFieldGenerationBounds B := a.imp fun _ a => ⟨a.1, fun σ b => h (a.2 σ b)⟩
theorem action_order_condition.mono (a : action_order_condition r A) (h : A ≤ B) (d : r ∣ r') : action_order_condition r' B := fun q O σ p n v i => h (a q O σ p (mt (·.trans d) n) v i)
theorem valuation_parameter_of_dvd {N : Subgroup InvariantTensorStabilizer} (a : mem_and_fixed_by_compatible_automorphisms r N) (d : r ∣ r') : mem_and_fixed_by_compatible_automorphisms r' N := fun q O σ p n => a q O σ p (mt (·.trans d) n)
theorem exists_positive_chart_radius (h_loc_9632 : chart_index_and_discriminant_condition) (k : Equ_100) [FiniteDimensional ℚ k] : ∃ r, 0 < r ∧ mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k) :=
  have := exists_extension_matrix_data k; ⟨_, Int.natAbs_pos.2 (discr_ne_zero k), (h_loc_9632 k).2⟩
theorem NumberFieldGenerationBounds.exists_common_coordinate_indexing (h_loc_9632 : chart_index_and_discriminant_condition) (a : NumberFieldGenerationBounds A) : A.index ≠ 0 := by
  obtain ⟨k', _, a⟩ := a
  have := exists_extension_matrix_data k'
  have : (BoundedAnalyticChart k').FiniteIndex := ⟨(h_loc_9632 k').1 ▸ finrank_pos.ne'⟩
  exact (Subgroup.finiteIndex_of_le (H := (BoundedAnalyticChart k').subgroupOf (BoundedAnalyticChart k)) a).index_ne_zero
theorem exists_alg_closed_valuation_extension (differential_span_of_derivation_stability : absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) : ∃ c : ℕ, ∀ (k : Equ_100) [FiniteDimensional ℚ k] (A : Subgroup (BoundedAnalyticChart k)) (τ : BoundedAnalyticChart k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → NumberFieldGenerationBounds A → mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k) → action_order_condition r A → ∃ (p : ℕ) (v : Pad_200 p), ∃ g ∈ A, IntegralValuations_3.val_166 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := differential_span_of_derivation_stability.imp fun c h k _ A τ r n tendsto_inv_pow_at_top_zero ⟨k', _, o⟩ u u' => by
  have := exists_extension_matrix_data k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (BoundedAnalyticChart k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, bounded_analytic_chart_antitone le_sup_left m⟩, o _ (bounded_analytic_chart_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendsto_inv_pow_at_top_zero
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (h_loc_9632 k).1] using f⟩
end
section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} (R : PrimeAnalyticFamily C k y) {M N : ℕ} {σ τ s : BoundedAnalyticChart k}
theorem mem_level_three_of_related (l : ℕ) [Fact l.Prime] (σ : BoundedAnalyticChart k) : local_bracket_compatibility D.L (R.ϱ l σ) := (R.ex σ).elim fun u h => (R.lim σ u h l).1
variable {R}
theorem period_growth_mul_left_right (h : R.PeriodGrowthBounds N σ τ) (a b : BoundedAnalyticChart k) : R.PeriodGrowthBounds N (a * σ * b) (a * τ * b) := fun l _ => by
  have := (SeparatingLevelCoordinates.mul (v := exists_homogeneous_polynomial_over_algebra l) (mem_level_three_of_related R l a).2.1 (h l) one_pos.le (norm_nonneg _)).mul (mem_level_three_of_related R l b).2.1 (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
theorem period_growth_symm (h : R.PeriodGrowthBounds N σ τ) : R.PeriodGrowthBounds N τ σ := fun l _ => neg_sub (R.ϱ l σ) _ ▸ separating_coordinates_neg (v := exists_homogeneous_polynomial_over_algebra l) (h l)
theorem period_growth_trans (h : R.PeriodGrowthBounds N σ τ) (h' : R.PeriodGrowthBounds N τ s) : R.PeriodGrowthBounds N σ s := fun l _ =>
  sub_add_sub_cancel (R.ϱ l σ) (R.ϱ l τ) _ ▸ SeparatingLevelCoordinates.add (v := exists_homogeneous_polynomial_over_algebra l) (h l) (h' l)
variable (R) in
def K (N : ℕ) : Subgroup (BoundedAnalyticChart k) where
  carrier := {σ | R.PeriodGrowthBounds N σ 1}
  one_mem' l _ i j := by simp
  mul_mem' {a b} p q := period_growth_trans (by simpa using period_growth_mul_left_right p 1 b) q
  inv_mem' {a} p := period_growth_symm (by simpa using period_growth_mul_left_right p a⁻¹ 1)
instance : (K R N).Normal := ⟨fun a p g => show R.PeriodGrowthBounds _ _ 1 by simpa using period_growth_mul_left_right p g g⁻¹⟩
theorem period_growth_iff_inv_mul_mem : R.PeriodGrowthBounds N σ τ ↔ τ⁻¹ * σ ∈ K R N :=
  ⟨fun h => show R.PeriodGrowthBounds _ _ 1 by simpa using period_growth_mul_left_right h τ⁻¹ 1, fun h => by simpa using period_growth_mul_left_right h τ 1⟩
theorem filtration_mono (h : M ∣ N) : K R N ≤ K R M := fun _ a l _ i j => (a l i j).trans (padic_norm_le_of_dvd_1 h)
theorem radius_of_mem_prime_power_kernel {l j : ℕ} [Fact l.Prime] (h : σ ∈ K R (l ^ j)) : recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ j) (R.ϱ l σ - 1) := by simpa using h l
theorem mab_100 {n l : ℕ} [Fact l.Prime] {r : ℝ} {X Y A B : transform_compatible n ℚ_[l]} (p : recursive_degree_bound_1 r (X - A)) (q : recursive_degree_bound_1 r (Y - B)) : recursive_degree_bound_1 r (X - Y) ↔ recursive_degree_bound_1 r (A - B) :=
  ⟨fun h => (by abel : -(X - A) + (X - Y) + (Y - B) = A - B) ▸ (SeparatingLevelCoordinates.add (v := exists_homogeneous_polynomial_over_algebra l) (separating_coordinates_neg p) h).add q, fun h =>
    (by abel : X - A + (A - B) + -(Y - B) = X - Y) ▸ (SeparatingLevelCoordinates.add (v := exists_homogeneous_polynomial_over_algebra l) p h).add (separating_coordinates_neg q)⟩
theorem mem_level_iff_period_congruence (o : 0 < N) {u} (h : C.GaloisLevelCompatibility σ.1 y y u) : σ ∈ K R N ↔ ConjugatePeriodLattice N (u N) 1 := (forall₂_congr fun (l : ℕ) (_ : Fact l.Prime) => by
  exact mab_100 ((R.lim σ u h l).2 N o) fun i j => by simp [complex_linear_map_of_rational, pairing_condition_of_abs_det_le, one_apply]).trans (conjugate_period_lattice_iff_local o).symm
variable (R)
theorem congruence_index_ne_zero_and_le (o : 0 < N) : (K R N).index ≠ 0 ∧ (K R N).index ≤ N ^ D.n ^ 2 := by
  choose u h using R.ex
  have : NeZero N := ⟨o.ne'⟩
  exact card_matrix_zmod_1 D.n N ▸ galois_weight_support_bound _ (fun σ => (u σ N).map Int.cast) fun a b e => period_growth_iff_inv_mul_mem.1 fun l _ =>
    (mab_100 ((R.lim b _ (h b) l).2 N o) ((R.lim a _ (h a) l).2 N o)).2 ((conjugate_period_lattice_iff_local o).1 (fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)) l)
theorem generation_bounds_of_level_pos (o : 0 < N) : NumberFieldGenerationBounds (K R N) := (R.exists_finite_valuation_neighborhood N o).imp fun _ a => ⟨a.1, fun σ m => (a.2 σ m).elim fun _ b => (mem_level_iff_period_congruence o b.1).2 b.2⟩
end
section
variable {n : ℕ} {F : Type} [Field F]
theorem idempotent_glue_mul {A : Type} [Ring A] {ε a b c d : A} (e : ε * ε = ε) (p : Commute ε a) (q : Commute ε c) :
    (ε * a + (1 - ε) * c) * (ε * b + (1 - ε) * d) = ε * (a * b) + (1 - ε) * (c * d) := by
  have r : ∀ x, ε * (ε * x) = ε * x := fun x => by rw [← mul_assoc, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← p.left_comm, ← q.left_comm, r]; abel
theorem idempotent_extension_mul {A : Type} [Ring A] {ε a : A} (e : ε * ε = ε) (p : Commute ε a) (b : A) :
    (ε * a + (1 - ε)) * (ε * b + (1 - ε)) = ε * (a * b) + (1 - ε) := by
  simpa only [mul_one] using idempotent_glue_mul (b := b) (d := 1) e p (Commute.one_right ε)
theorem aeval_matrix_map {F' : Type} [Field F'] (i : F →+* F') (A : transform_compatible n F) (P : Polynomial F) :
    (Polynomial.aeval A P).map i = Polynomial.aeval (A.map i) (P.map i) :=
  Polynomial.map_aeval_eq_aeval_map (ψ := i.mapMatrix) (RingHom.ext fun x => Matrix.ext fun a b => by
    simp [algebraMap_matrix_apply, apply_ite i]) P A
theorem mul_vec_mem_of_mem_adjoin {F' : Type} [Field F'] (i : F →+* F') {A x : transform_compatible n F} (h : x ∈ Algebra.adjoin F {A}) : x.map i ∈ Algebra.adjoin F' {A.map i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (aeval_matrix_map i A P).symm⟩
theorem complex_linear_map_eq_complexification {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (A : transform_compatible n ℚ) : (complex_linear_map_of_rational A).map i = com_124 A := Matrix.ext fun _ _ => map_ratCast i _
variable {ε g : transform_compatible n ℂ}
theorem matrix_complexity_le_dimension (g : transform_compatible n ℂ) : matrix_complexity g ≤ n := by
  classical
  rw [matrix_complexity, show spectrum ℂ g = ↑g.charpoly.roots.toFinset from Set.ext fun x => by
    simp [mem_spectrum_iff_isRoot_charpoly, g.charpoly_monic.ne_zero], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
theorem matrix_complexity_idempotent_pow (e : ε * ε = ε) (c : Commute ε g) (u : IsUnit g) (t : transform_valuation_condition g) {m : ℕ} (o : 0 < m) :
    matrix_complexity (ε * g ^ m + (1 - ε)) = matrix_complexity (ε * g + (1 - ε)) := by
  have p : ∀ m : ℕ, ε * g ^ m + (1 - ε) = (ε * g + (1 - ε)) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_succ', ← h, idempotent_extension_mul e c]
  have s : ∀ μ ∈ spectrum ℂ (ε * g + (1 - ε)), ∃ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, z.1 = μ := fun μ a => by
    obtain rfl | d := eq_or_ne μ 1
    · exact ⟨1, one_mem _, rfl⟩
    have : μ ∈ spectrum ℂ g := fun b => a <| by
      have k := (Algebra.commutes μ ε).symm
      have := idempotent_glue_mul (b := algebraMap ℂ _ μ - 1) (d := algebraMap ℂ _ μ - g) e (Commute.sub_right k c) (Commute.sub_right k (.one_right ε))
      rw [show ε * (algebraMap ℂ _ μ - g) + (1 - ε) * (algebraMap ℂ _ μ - 1) = algebraMap ℂ _ μ - (ε * g + (1 - ε)) by noncomm_ring,
        show algebraMap ℂ (transform_compatible n ℂ) μ - 1 = algebraMap ℂ _ (μ - 1) by simp, Algebra.commutes (μ - 1), ← add_mul, add_sub_cancel, one_mul] at this
      have w := (isUnit_iff_isUnit_det _).1 (this ▸ IsUnit.mul b ((sub_ne_zero.2 d).isUnit.map _))
      rw [det_mul] at w
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left w)
    exact ⟨.mk0 μ (spectrum.ne_zero_of_mem_of_unit (a := u.unit) this), Subgroup.subset_closure this, rfl⟩
  rw [p, matrix_complexity, spectrum.map_pow_of_pos _ o]
  refine Set.InjOn.ncard_image fun μ a ν b h => ?_
  obtain ⟨⟨z, a', rfl⟩, w, b', rfl⟩ := And.intro (s μ a) (s ν b)
  exact congrArg Units.val (div_eq_one.1 (t _ (div_mem a' b') (isOfFinOrder_iff_pow_eq_one.2 ⟨m, o, by
    rw [div_pow, div_eq_one]; exact Units.ext h⟩)))
theorem matrix_complexity_idempotent_conj {W A B : transform_compatible n ℂ} (u : IsUnit W) (c : Commute ε W) (h : W * A = B * W) : matrix_complexity (ε * B + (1 - ε)) = matrix_complexity (ε * A + (1 - ε)) := by
  obtain ⟨W, rfl⟩ := u
  rw [matrix_complexity, matrix_complexity, ← spectrum.units_conjugate (u := W) (a := ε * A + _), (W.mul_inv_eq_iff_eq_mul (c := ε * B + (1 - ε))).2]
  rw [mul_add, add_mul, mul_assoc, ← h, c.left_comm, mul_sub, sub_mul, c.eq, mul_one, one_mul]
open MvPolynomial in
theorem exists_polynomial_matrix_complexity_bound (h : intermediate_field_condition_46) (ε : transform_compatible n ℂ) : ∃ d, ∀ g : transform_compatible n ℂ, ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ d ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : transform_compatible n ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → matrix_complexity (ε * g + (1 - ε)) ≤ matrix_complexity (ε * g' + (1 - ε)) := by
  choose 𝒬 q using h n
  choose s s1 s2 using fun m => (Submodule.fg_span_iff_fg_span_finset_subset (𝒬 m)).1 (IsNoetherian.noetherian (Ideal.span (𝒬 m)))
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : transform_compatible n ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  refine ⟨(Finset.range n).sup fun m => (s m).sup fun Q => (f Q).totalDegree, fun g => ?_⟩
  obtain o | ⟨m, o⟩ := (matrix_complexity (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ s m, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q m ℂ _).2 fun Q a => (Submodule.span_le (p := RingHom.ker (aeval _))).2 c ((s2 m).le (Submodule.subset_span a)))
      (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  exact ⟨f Q, Finset.le_sup_of_le (Finset.mem_range.2 (o.ge.trans (matrix_complexity_le_dimension _))) (Finset.le_sup (f := fun Q => (f Q).totalDegree) a), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q m ℂ _).1 d Q (s1 m a))))⟩
end
section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} {R : PrimeAnalyticFamily C k y} {σ : BoundedAnalyticChart k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) {ε : transform_compatible D.n ℂ}
theorem representation_mem_adjoin_ad (log : polynomial_relation_condition_18) (h : σ ∈ K R (l ^ 2)) {a} (p : RationalMatrixFamilyBounds D.L (R.ϱ l σ) a) : R.ϱ l σ ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a} :=
  ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).2 a p).2.2 fun a b => (radius_of_mem_prime_power_kernel h a b).trans_lt (by
    rw [← Padic.norm_p]; exact pow_lt_self_of_lt_one₀ (coordinate_bound_pos_and_attained (Fact.out : l.Prime).pos) Padic.norm_p_lt_one one_lt_two)
theorem commute_of_congruence_kernel (log : polynomial_relation_condition_18) (h : σ ∈ K R (l ^ 2)) (e : satisfies_hypersurface_equations D ε) : Commute ε ((R.ϱ l σ).map i) :=
  (log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).1.elim fun _ p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (mul_vec_mem_of_mem_adjoin i (representation_mem_adjoin_ad log h p)) (by rw [map_matrix_ad]; exact e.2.1 _)
theorem coordinate_bound_pow_invariant (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h : σ ∈ K R (l ^ 2)) (e : satisfies_hypersurface_equations D ε) {m : ℕ} (o : 0 < m) :
    integral_field_realization_norm_of_coords i ε (R.ϱ l (σ ^ m)) = integral_field_realization_norm_of_coords i ε (R.ϱ l σ) := by
  rw [integral_field_realization_norm_of_coords, map_pow, Matrix.map_pow]
  exact matrix_complexity_idempotent_pow e.1 (commute_of_congruence_kernel i log h e) ((mem_level_three_of_related R l σ).1.1.map i.mapMatrix) ((mul_le_small_rpow _).1 l i _ (radius_of_mem_prime_power_kernel h)) o
theorem complexification_commutes_with_image {W : transform_compatible D.n ℚ_[l]} (h : ParameterIdentities D W) : ∀ ω ∈ finite_scale_index.W.matrix_sequence_congruence D, Commute (com_124 ω) (W.map i) := fun ω a => by
  rw [← complex_linear_map_eq_complexification i]; exact Commute.map (h ω a).symm i.mapMatrix
theorem commute_parameter_map (h_loc_23459 : valuation_condition_over_number_fields_1) {W : transform_compatible D.n ℚ_[l]} (h : ParameterIdentities D W) (e : satisfies_hypersurface_equations D ε) : Commute ε (W.map i) := by
  obtain ⟨s, a, -, b, -⟩ := (h_loc_23459 D).2
  exact Commute.span_left (by rintro _ ⟨ω, c, rfl⟩; exact complexification_commutes_with_image i h ω c) ε (b.le (Submodule.subset_span ((a ε).2 e)))
theorem coordinate_bound_of_automorphism_pow (h_loc_23459 : valuation_condition_over_number_fields_1) {W : transform_compatible D.n ℚ_[l]} {δ : transform_compatible D.n ℚ} {c e : ℕ} (u : local_bracket_compatibility D.L W) (h : ParameterIdentities D W) (p : W * complex_linear_map_of_rational δ ^ e = R.ϱ l σ ^ c * W)
    (q : satisfies_hypersurface_equations D ε) (j : ℕ) : integral_field_realization_norm_of_coords i ε (R.ϱ l (σ ^ (c * j))) = matrix_complexity (ε * com_124 δ ^ (e * j) + (1 - ε)) :=
  matrix_complexity_idempotent_conj (u.1.1.map i.mapMatrix) (commute_parameter_map i h_loc_23459 h q) (by
    rw [← complex_linear_map_eq_complexification i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact ((SemiconjBy.pow_right p j).map i.mapMatrix).eq)
end
theorem con_101 (exists_monic_division_degree_bound : kernel_generator_valuation_condition) (ne : intermediate_field_condition_46) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ,
    ∀ {C : D.LevelIndexedCoordinateFamily} {k y} (R : PrimeAnalyticFamily C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (BoundedAnalyticChart k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, satisfies_hypersurface_equations D ε → ∀ τ ∈ K R (l ^ 2), integral_field_realization_norm_of_coords i ε (R.ϱ l τ) ≤ integral_field_realization_norm_of_coords i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (h_loc_23459 D).2
  choose d Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using exists_polynomial_matrix_complexity_bound (n := D.n) ne
  refine (exists_monic_division_degree_bound (Fin D.n) l (s.sup d) s.card).imp fun c h C k y R i G G₂ g₀ m p p' nm reindex_sigma_of_admissible => ?_
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), integral_field_realization_norm_of_coords i ε (R.ϱ l τ) ≤ integral_field_realization_norm_of_coords i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_of_bounded (S := K R (l ^ 2)) (fun τ => integral_field_realization_norm_of_coords i ε (R.ϱ l τ)) (fun _ => matrix_complexity_le_dimension _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero reindex_sigma_of_admissible τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (coordinate_bound_pow_invariant i mul_le_small_rpow log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨reindex_sigma_of_admissible⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, iterate_two_pow_le_ack, e0, iterate_ack_le_higher_ack, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => radius_of_mem_prime_power_kernel (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨(bracket_quadratic_form_le _ _).trans (Finset.le_sup (s.equivFin.symm j).2), g (s.equivFin.symm j), definable_formula_exists_arrays _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, iterate_ack_le_higher_ack _ b.1 fun u v => (radius_of_mem_prime_power_kernel b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ iterate_two_pow_le_ack
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (eva_104 ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end finite_scale_index.integral_polynomial_hypothesis.B
