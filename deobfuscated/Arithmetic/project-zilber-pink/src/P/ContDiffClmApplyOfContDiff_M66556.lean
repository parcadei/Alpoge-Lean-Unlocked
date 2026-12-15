import P.ExistsUniformValuationBoundOfIsAlgebra_M54073

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.PolynomialExtension
open MvPolynomial weierstrass_series_ideal
open SiegelGeometry.F

variable {A ι : Type} {𝓕 : ℕ → Set (A → ℂ)} {Z Z' : Set A} {V : Set (A → ℂ)} {m m' w w₀ k a b : ℕ} {f s : A → ℂ}
theorem independent_restrictions_of_family [Fintype ι] (g : ι → A → ℂ) (h : ∀ i, g i ∈ V) (l : ∀ c : ι → ℂ, (∀ y ∈ Z, ∑ i, c i * g i y = 0) → c = 0)
    (e : m ≤ Fintype.card ι) : has_independent_restrictions V Z m := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin m).trans_le e)
  refine ⟨g ∘ j, fun _ => h _, fun c z => funext fun i => ?_⟩
  have := l (Function.extend j c 0) fun y hy => .trans ?_ (z y hy)
  · simpa [j.injective.extend_apply] using congrFun this (j i)
  · refine (Fintype.sum_of_injective j j.injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hi]; simp
    · rw [j.injective.extend_apply]; rfl
theorem place_order_antitone (h : has_independent_restrictions V Z m) (e : m' ≤ m) : has_independent_restrictions V Z m' :=
  let ⟨g, a, b⟩ := h; independent_restrictions_of_family g a b (by rwa [Fintype.card_fin])
theorem local_bound_sub (h : has_independent_restrictions V Z' m) (e : Z' ⊆ Z) : has_independent_restrictions V Z m := let ⟨g, a, b⟩ := h; ⟨g, a, fun c z => b c fun y m => z y (e m)⟩
theorem valuation_le_iff_inv_mul_mem_comap : log_height_le_finrank_mul V Z m ↔ ¬ has_independent_restrictions V Z (m + 1) := by
  refine ⟨fun h h' => absurd (independent_restrictions_le_height_bound h' h) (by omega), fun h g a => by_contra fun c => h ⟨g, a, fun x z => ?_⟩⟩
  exact by_contra fun n => c ⟨x, n, z⟩
theorem family_le_mono (h : log_height_le_finrank_mul V Z m) (e : m ≤ m') (e' : Z' ⊆ Z) : log_height_le_finrank_mul V Z' m' :=
  valuation_le_iff_inv_mul_mem_comap.2 fun c => absurd (independent_restrictions_le_height_bound (local_bound_sub c e') h) (by omega)
theorem local_rank_bound_of_over : has_independent_restrictions V Z 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩
def polynomial_family_relation (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (f : A → ℂ) : Prop := ∀ k, ∀ g ∈ 𝓕 k, (∀ y ∈ Z, f y * g y = 0) → ∀ y ∈ Z, g y = 0
section
variable (G : GradedFractionGenerators 𝓕)
include G
theorem exists_simultaneous_valuation_witness [Fintype ι] {g : ι → A → ℂ} (h : ∀ i, g i ∈ 𝓕 k) (c : ι → ℂ) : (fun y => ∑ i, c i * g i y) ∈ 𝓕 k := by
  have := (fg_adjoin_and_is_transcendence_basis G k).sum_mem (t := Finset.univ) fun i _ => (fg_adjoin_and_is_transcendence_basis G k).smul_mem (c i) (h i)
  exact (funext fun y => by simp : ∑ i, c i • g i = fun y => ∑ i, c i * g i y) ▸ this
theorem con_101 (hf : f ∈ 𝓕 w) (n : polynomial_family_relation 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (h : has_independent_restrictions (𝓕 k) Z a) (h' : has_independent_restrictions (𝓕 (w + k)) Z' b) :
    has_independent_restrictions (𝓕 (w + k)) Z (a + b) := by
  obtain ⟨g, g1, g2⟩ := h
  obtain ⟨t, t1, t2⟩ := h'
  refine independent_restrictions_of_family (Sum.elim (fun i => f * g i) t) (by rintro (i | i); exacts [G.mul _ _ _ hf _ (g1 i), t1 i]) (fun c l => ?_) (by simp)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.mul_apply] at l
  have r : (fun i => c (.inr i)) = 0 := t2 _ fun y m => by simpa [z y m] using l y (e m)
  have q : (fun i => c (.inl i)) = 0 := g2 _ (n k _ (exists_simultaneous_valuation_witness G g1 _) fun y m => by
    have := l y m
    simp only [show ∀ i, c (.inr i) = 0 from congrFun r, zero_mul, Finset.sum_const_zero, add_zero] at this
    rw [Finset.mul_sum, ← this]; exact Finset.sum_congr rfl fun _ _ => by ring)
  funext i; rcases i with i | i
  exacts [congrFun q i, congrFun r i]
theorem up (hf : f ∈ 𝓕 w) (n : polynomial_family_relation 𝓕 Z f) (h : has_independent_restrictions (𝓕 k) Z a) (i : ℕ) : has_independent_restrictions (𝓕 (i * w + k)) Z a := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [show (i + 1) * w + k = w + (i * w + k) by ring]; exact con_101 G hf n (Set.empty_subset _) (by simp) ih local_rank_bound_of_over
theorem value_direct_sum_ge_log_card (hf : f ∈ 𝓕 w) (n : polynomial_family_relation 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (p : 0 < w₀) (i : ℕ)
    (h : ∀ j ≤ i, has_independent_restrictions (𝓕 (j * w * w₀ + k)) Z' b) : has_independent_restrictions (𝓕 (i * w * w₀ + k)) Z (i * b) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  induction i with
  | zero => simpa using local_rank_bound_of_over
  | succ i ih =>
    have q : (i + 1) * w * v.succ + k = w + (v * w + (i * w * v.succ + k)) := by rw [Nat.succ_eq_add_one]; ring
    have := h _ le_rfl
    rw [q] at this ⊢
    rw [add_one_mul]
    exact con_101 G hf n e z (up G hf n (ih fun j hj => h j (by omega)) v) this
end

theorem mat_100 : polynomial_degree_condition_11 := by
  intro A 𝓕 Z Z' f s w w₀ e δ G l p p₀ hf hs z n
  have c := fun k b (h : has_independent_restrictions (𝓕 k) Z' b) i => value_direct_sum_ge_log_card G hf (fun k g m => (n k g m).1) l z p₀ i
    fun j _ => up G hs (fun k g m => (n k g m).2) h (j * w)
  refine ⟨fun d k => valuation_le_iff_inv_mul_mem_comap.2 fun h => absurd (independent_restrictions_le_height_bound (c _ _ h (k + 1)) (d _)) (not_le.2 ?_), fun d => ?_⟩
  · rw [show (k + 1) * w * w₀ + k + 1 = (w * w₀ + 1) * (k + 1) by ring, mul_pow, pow_succ (k + 1)]
    nlinarith
  · refine Set.eq_empty_of_forall_notMem fun y m => absurd (independent_restrictions_le_height_bound (c 0 1 ⟨fun _ _ => 1, fun _ => G.algebraic_relation_of_cofinite_specializations 1, fun a q => ?_⟩ (δ + 1))
      (d _)) (by simp)
    funext i; simpa [Subsingleton.elim i 0] using q y m

theorem function_family_on_set.nz (h : function_family_on_set 𝓕 Z) (hf : f ∈ 𝓕 w) (n : ∃ y ∈ Z, f y ≠ 0) : polynomial_family_relation 𝓕 Z f := fun k g m z =>
  (h.2 _ _ _ hf _ m z).resolve_left fun c => let ⟨y, a, b⟩ := n; b (c y a)
theorem exists_derivative_valuation_step : field_restriction_condition := by
  refine fun e => ⟨e.factorial + 3 * e + 4, fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_⟩
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using function_family_on_set.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have evr_100 : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := independent_restrictions_le_height_bound (value_direct_sum_ge_log_card (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (function_family_on_set.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine place_order_antitone (homogeneous_relation_bound_2 G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.algebraic_relation_of_cofinite_specializations 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)

theorem measure_estimate_of_continuous_graph (U : Submodule ℂ (A → ℂ)) {𝒞 : Set (Set A)} (h : 𝒞.Finite) (n : ∀ C ∈ 𝒞, ∃ t ∈ U, ∃ y ∈ C, t y ≠ 0) :
    ∃ t ∈ U, ∀ C ∈ 𝒞, ∃ y ∈ C, t y ≠ 0 := by
  haveI := h.to_subtype
  choose t a y b c using fun C : 𝒞 => n C C.2
  obtain ⟨x, m, q⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U (fun C => LinearMap.proj (y C)) fun C => ⟨t C, a C, c C⟩
  exact ⟨x, m, fun C hC => ⟨_, b ⟨C, hC⟩, q ⟨C, hC⟩⟩⟩
variable {κ : Type} {X W : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {k₀ : ℕ}
theorem closed_subset_1 (h : Closed_1 X V W) : W ⊆ X := by obtain ⟨T, -, rfl⟩ := h; exact Set.sep_subset _ _
section
variable (M : ProjectiveGradedGenerators X θ 𝒯 𝓕 k₀)
include M
theorem residue_factors_through_zmod (hf : f ∈ 𝓕 w) : ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous w ∧ ∀ y ∈ X, f y = 0 ↔ eval (θ y) P = 0 := by
  obtain ⟨P, a, b⟩ := M.full w _ (mul_comm w k₀ ▸ exists_uniform_valuation_bound_of_is_algebraic M.transfer_invariant_valuation_predicate hf k₀)
  exact ⟨P, a, fun y m => by rw [← b y m, Pi.pow_apply, pow_eq_zero_iff M.dyadic_quadratic_valuation_bound.2.1.ne']⟩
theorem local_parameter (hf : f ∈ 𝓕 w) : Closed_1 X (exists_valuation_comparison_family θ) {y ∈ X | f y = 0} := by
  obtain ⟨P, a, b⟩ := residue_factors_through_zmod M hf
  exact ⟨{fun y => eval (θ y) P}, by rintro _ rfl; exact ⟨w, P, a, fun _ => trivial, rfl⟩,
    Set.ext fun y => and_congr_right fun m => by simp [b y m]⟩
theorem field_condition_of_nonempty_compatible (h : matrix_domain_condition X (exists_valuation_comparison_family θ) W) : function_family_on_set 𝓕 W := ⟨h.2.1, fun _ _ _ a _ b z =>
  (h.2.2 _ _ (local_parameter M a) (local_parameter M b) fun y m => (mul_eq_zero.1 (z y m)).imp (⟨closed_subset_1 h.1 m, ·⟩) (⟨closed_subset_1 h.1 m, ·⟩)).imp
    (fun c _ m => (c m).2) fun c _ m => (c m).2⟩
theorem exists_mem_filtration_multiple (hf : f ∈ exists_valuation_comparison_family θ) : ∃ d, f ∈ 𝓕 (k₀ * d) := by
  obtain ⟨d, P, a, -, rfl⟩ := hf
  exact ⟨d, funext (ev (fun i y => θ y i) P) ▸ pow_mul_mem_of_span_mul_le M.transfer_invariant_valuation_predicate M.dyadic_quadratic_valuation_bound.2.2 a⟩
theorem polynomial_relation_union {𝒞 : Set (Set A)} (h : ∀ C ∈ 𝒞, matrix_domain_condition X (exists_valuation_comparison_family θ) C) (hf : f ∈ 𝓕 w) (n : ∀ C ∈ 𝒞, ∃ y ∈ C, f y ≠ 0) :
    polynomial_family_relation 𝓕 (⋃₀ 𝒞) f := fun k g m z _ ⟨C, a, b⟩ => function_family_on_set.nz (field_condition_of_nonempty_compatible M (h C a)) hf (n C a) k g m (fun y c => z y ⟨C, a, c⟩) _ b
theorem eventually_exists_separating_form {Y : Set A} (hY : Closed_1 X (exists_valuation_comparison_family θ) Y) (l : W ⊆ X) (n : ¬ W ⊆ Y) :
    ∃ d, ∀ d' ≥ d, ∃ χ ∈ 𝓕 (k₀ * d'), (∀ y ∈ Y, χ y = 0) ∧ ∃ y ∈ W, χ y ≠ 0 := by
  obtain ⟨T, a, rfl⟩ := hY
  obtain ⟨y, m, q⟩ := Set.not_subset.1 n
  obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨l m, by simpa using c⟩
  obtain ⟨d, hd⟩ := exists_mem_filtration_multiple M (a g1)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.dyadic_quadratic_valuation_bound.1.ne y (l m))
  refine ⟨d, fun d' e => ⟨g * (θ · c) ^ (d' - d), ?_, fun x hx => by simp [hx.2 g g1], y, m, mul_ne_zero g2 (pow_ne_zero _ hc)⟩⟩
  rw [show k₀ * d' = k₀ * d + k₀ * (d' - d) by rw [← mul_add, Nat.add_sub_cancel' e]]
  exact M.transfer_invariant_valuation_predicate.mul _ _ _ hd _ (exists_uniform_valuation_bound_of_is_algebraic M.transfer_invariant_valuation_predicate (M.dyadic_quadratic_valuation_bound.2.2 c) _)
end

theorem add (n1 : exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) : dedekind_domain_condition_22 := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M N W hW inj
  have c := fun i => (n1 _ _ _ (exists_bounded_integer_kernel_generators _ _ _ _ _ M.dyadic_quadratic_valuation_bound.1).1).2.2.1 (W '' {j | j ≠ i}) (Set.toFinite _) (by rintro _ ⟨j, -, rfl⟩; exact (hW j).1)
  choose d hd using fun i => eventually_exists_separating_form M (c i).1 (closed_subset_1 (hW i).1) fun l => by
    obtain ⟨_, ⟨j, a, rfl⟩, b⟩ := (c i).2 _ (hW i) l
    exact a (inj _ _ b).symm
  choose χ x1 deformed_anticommutator cubic_parameter_bound using fun i => hd i _ (Finset.le_sup (f := d) (Finset.mem_univ i))
  refine ⟨k₀ * Finset.univ.sup d, fun k m h => ?_⟩
  choose g g1 g2 using h
  refine independent_restrictions_of_family (fun p : Σ i, Fin (m i) => g p.1 p.2 * χ p.1) (fun p => M.transfer_invariant_valuation_predicate.mul _ _ _ (g1 _ _) _ (x1 _)) (fun a z => ?_) (by simp)
  funext ⟨i, t⟩
  refine congrFun (g2 i (fun t => a ⟨i, t⟩) (function_family_on_set.nz (field_condition_of_nonempty_compatible M (hW i)) (x1 i) (cubic_parameter_bound i) _ _ (exists_simultaneous_valuation_witness M.transfer_invariant_valuation_predicate (g1 i) _) fun y q => ?_)) t
  rw [← z y (Set.mem_iUnion.2 ⟨i, q⟩), Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ n => ?_) (by simp), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring
  · simp [deformed_anticommutator j y ⟨_, ⟨i, n.symm, rfl⟩, q⟩]

theorem exists_matrix_domain_subset [Fintype κ] (mul_106 : projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (det_is_unit_1 : minimal_prime_principal_extension_bound) (M : ProjectiveGradedGenerators X θ 𝒯 𝓕 k₀) {C : Set A} (hC : matrix_domain_condition X (exists_valuation_comparison_family θ) C) (hf : f ∈ 𝓕 w)
    (h : Maximal (fun W => matrix_domain_condition X (exists_valuation_comparison_family θ) W ∧ W ⊆ {y ∈ C | f y = 0}) W) : dim X (exists_valuation_comparison_family θ) C ≤ dim X (exists_valuation_comparison_family θ) W + 1 := by
  obtain ⟨P, p1, p2⟩ := residue_factors_through_zmod M hf
  obtain ⟨y, m⟩ := h.1.1.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.dyadic_quadratic_valuation_bound.1.ne y (closed_subset_1 h.1.1.1 m))
  obtain ⟨a, b⟩ := (mul_106 _ _ _ _ _ M.dyadic_quadratic_valuation_bound.1).2 c
  obtain ⟨a1, a2, -⟩ := a C hC ⟨y, (h.1.2 m).1, hc⟩
  obtain ⟨evr_100, blm_100, T, def_100, par_102⟩ := a W h.1.1 ⟨y, m, hc⟩
  have ana_103 : ∀ {Y Y' : Set A}, Y ⊆ Y' → vanishing_of_homogeneous_saturation θ c Y' ≤ vanishing_of_homogeneous_saturation θ c Y := fun l =>
    vanishingIdeal_anti_mono (Set.image_mono fun _ q => ⟨l q.1, q.2⟩)
  have hn : ∀ {I J : Ideal _}, I ≤ J → exists_homogenization X θ J ⊆ exists_homogenization X θ I := fun l _ q => ⟨q.1, fun R r => q.2 R (l r)⟩
  have le : vanishing_of_homogeneous_saturation θ c C ⊔ Ideal.span {P} ≤ vanishing_of_homogeneous_saturation θ c W := sup_le (ana_103 fun _ q => (h.1.2 q).1) (by
    rw [Ideal.span_singleton_le_iff_mem]
    rintro _ ⟨x, ⟨q, -⟩, rfl⟩
    have := cont_diff_at_smul_fderiv_apply p1 (θ x) (θ x c)⁻¹
    rw [show aeval (θ x) P = 0 from (p2 x (closed_subset_1 h.1.1.1 q)).1 (h.1.2 q).2, zero_mul] at this
    exact this)
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Ideal.exists_minimalPrimes_le le
  have l1 := le_sup_left.trans bracket_quadratic_form_le.1.2
  obtain ⟨s1, s2⟩ := (b Q ((ana_103 (closed_subset_1 hC.1)).trans l1)).2 bracket_quadratic_form_le.1.1 ⟨T, def_100, fun r => par_102 (definable_formula_exists_arrays r)⟩
  have e := h.eq_of_le ⟨s1, fun x r => ⟨a2 ▸ hn l1 r, (p2 x r.1).2
    (r.2 P (bracket_quadratic_form_le.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))) _ p1)⟩⟩ (blm_100 ▸ hn definable_formula_exists_arrays)
  rw [(exists_bounded_integer_kernel_generators _ _ _ _ _ M.dyadic_quadratic_valuation_bound.1).2 C c hC ⟨y, (h.1.2 m).1, hc⟩, (exists_bounded_integer_kernel_generators _ _ _ _ _ M.dyadic_quadratic_valuation_bound.1).2 W c h.1.1 ⟨y, m, hc⟩, e, s2]
  exact det_is_unit_1 _ _ _ _ a1 bracket_quadratic_form_le

theorem pow_mem_span_of_homogeneous (n1 : exists_symplectic_action_with_shift) (mul_106 : projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (det_is_unit_1 : minimal_prime_principal_extension_bound) : prime_field_condition_10 := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M Z T w w₀ δ e int_109 d hT p p₀ bp
  obtain ⟨ist_101, ite_101, ite_102, fou_104, -⟩ := n1 _ _ _ (exists_bounded_integer_kernel_generators _ _ _ _ _ M.dyadic_quadratic_valuation_bound.1).1
  generalize hr : dim X (exists_valuation_comparison_family θ) Z = r at d
  have key : ∀ j e, e + j = r → ∃ Y, Closed_1 X (exists_valuation_comparison_family θ) Y ∧ ideal_tuple_condition 𝓕 Y e (δ * (w * w₀ + 1) ^ (r * j)) ∧
      (∀ C, Maximal (fun W => matrix_domain_condition X (exists_valuation_comparison_family θ) W ∧ W ⊆ Y) C → e ≤ dim X (exists_valuation_comparison_family θ) C) ∧ Y ⊆ Z ∧ ∀ W, dim X (exists_valuation_comparison_family θ) W ≤ e →
        Maximal (fun W => matrix_domain_condition X (exists_valuation_comparison_family θ) W ∧ W ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0}) W → W ⊆ Y := by
    intro j
    induction j with
    | zero =>
      rintro e rfl
      exact ⟨Z, int_109.1, by simpa using d, fun C h => by rw [h.eq_of_le ⟨int_109, subset_rfl⟩ h.1.2]; exact hr.ge, subset_rfl,
        fun W _ h y m => (h.1.2 m).1⟩
    | succ j ih =>
      intro e he
      obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := ih (e + 1) (by omega)
      obtain ⟨𝒞, hc⟩ : ∃ 𝒞 : Set (Set A), ∀ C, C ∈ 𝒞 ↔ Maximal (fun W => matrix_domain_condition X (exists_valuation_comparison_family θ) W ∧ W ⊆ Y) C ∧
        ¬ C ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0} := ⟨{C | _}, fun _ => Iff.rfl⟩
      have group_action_of_lie_data : 𝒞.Finite := (ite_101 Y mixed_anticommutator_eq_scaled_delta).1.subset fun C h => ((hc C).1 h).1
      have sum_mul_map_sub_sum : ∀ C ∈ 𝒞, matrix_domain_condition X (exists_valuation_comparison_family θ) C := fun C h => ((hc C).1 h).1.1.1
      have ul : ⋃₀ 𝒞 ⊆ Y := fun y ⟨C, a, b⟩ => ((hc C).1 a).1.1.2 b
      obtain ⟨f, f1, f2⟩ := measure_estimate_of_continuous_graph (Submodule.span ℂ T) group_action_of_lie_data fun C h => by
        obtain ⟨y, m, q⟩ := Set.not_subset.1 ((hc C).1 h).2
        obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨distinguished_value_2 (ul ⟨C, h, m⟩), by simpa using c⟩
        exact ⟨g, Submodule.subset_span g1, y, m, g2⟩
      have hf : f ∈ 𝓕 w := (Submodule.span_le (p := fg_adjoin_and_is_transcendence_basis M.transfer_invariant_valuation_predicate w)).2 hT f1
      obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := ite_102 𝒞 group_action_of_lie_data fun C h => (sum_mul_map_sub_sum C h).1
      have c' := ist_101 _ _ u1 (local_parameter M hf)
      obtain ⟨s, s1, s2⟩ := measure_estimate_of_continuous_graph (fg_adjoin_and_is_transcendence_basis M.transfer_invariant_valuation_predicate w₀) (ite_101 _ c').1 fun C h => by
        obtain ⟨y, m⟩ := h.1.1.2.1
        obtain ⟨s, a, b⟩ := bp y (closed_subset_1 h.1.1.1 m)
        exact ⟨s, a, y, m, b⟩
      have exists_bezout_on_zero_locus := polynomial_relation_union M (fun C h => h.1.1) s1 s2
      rw [← (ite_101 _ c').2] at exists_bezout_on_zero_locus
      refine ⟨_, c', fun k => family_le_mono ((mat_100 _ _ _ _ f s w w₀ e _ M.transfer_invariant_valuation_predicate Set.inter_subset_left p p₀ hf s1 (fun _ m => m.2.2)
        fun k g m => ⟨polynomial_relation_union M sum_mul_map_sub_sum hf f2 k g m, exists_bezout_on_zero_locus k g m⟩).1 (fun k => family_le_mono (y2 k) le_rfl ul) k) ?_ subset_rfl, fun W h => ?_,
        fun _ m => distinguished_value_2 (ul m.1), fun W l h y m => ⟨?_, closed_subset_1 h.1.1.1 m, ?_⟩⟩
      · rw [mul_assoc δ, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by rw [mul_add]; omega)))
      · obtain ⟨C, a, b⟩ := mem_subfield_of_algebraic_sequence W h.1.1 fun _ m => (h.1.2 m).1
        have := exists_matrix_domain_subset mul_106 exists_bounded_integer_kernel_generators det_is_unit_1 M (sum_mul_map_sub_sum C a) hf ⟨⟨h.1.1, fun _ m => ⟨b m, (h.1.2 m).2.2⟩⟩, fun W' q l =>
          h.2 ⟨q.1, fun _ m => ⟨⟨C, a, (q.2 m).1⟩, closed_subset_1 q.1.1 m, (q.2 m).2⟩⟩ l⟩
        have := h_le_4472 C ((hc C).1 a).1
        omega
      · obtain ⟨C, a, b⟩ := (ite_102 _ (ite_101 Y mixed_anticommutator_eq_scaled_delta).1 fun C h => h.1.1.1).2 W h.1.1 ((ite_101 Y mixed_anticommutator_eq_scaled_delta).2 ▸ h_loc_9460 W (by omega) h)
        refine ⟨C, (hc C).2 ⟨a, fun q => ?_⟩, b m⟩
        have := h_le_4472 C a
        rw [← h.eq_of_le ⟨a.1.1, q⟩ b] at this
        omega
      · exact (Submodule.span_le (p := LinearMap.ker (LinearMap.proj y : (A → ℂ) →ₗ[ℂ] ℂ))).2 (fun g q => (h.1.2 m).2 g q) f1
  by_cases l : e ≤ r
  · obtain ⟨Y, -, y2, -, -, h_loc_9460⟩ := key (r - e) e (by omega)
    refine fun k => family_le_mono (y2 k) ?_ fun y ⟨W, a, b⟩ => h_loc_9460 W a.1.le a.2 b
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))))
  · refine fun k g _ => ⟨1, one_ne_zero, fun y ⟨W, a, _⟩ => (l ?_).elim⟩
    exact a.1 ▸ hr ▸ fou_104 _ _ fun _ m => (a.2.1.2 m).1

end finite_scale_index.indexed_polynomial_row.PolynomialExtension
