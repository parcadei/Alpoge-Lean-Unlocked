import Mathlib

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.IntermediateAlgebras
open IntermediateField Set Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L] (d : Derivation F L L)

theorem uniform_matrix_estimate_of_arithmetic [CharZero F] {a : L} (h : IsAlgebraic F a) : d a = 0 := by
  have e := d.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at e
  exact (mul_eq_zero.1 e.symm).resolve_left ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F a))

theorem up (k : Type) [Field k] [Algebra k L] (h : ∀ c, d (algebraMap k L c) = 0) : ∃ d' : Derivation k L L, ∀ a, d' a = d a :=
  ⟨Derivation.mk' ⟨⟨d, d.map_add⟩, fun c a => by
    show d (c • a) = c • d a
    rw [Algebra.smul_def, d.leibniz, h, smul_zero, add_zero, smul_eq_mul, ← Algebra.smul_def]⟩ d.leibniz, fun _ => rfl⟩

abbrev zpow_mul_mem_padic_int_iff : Module.End F L := d.toLinearMap
abbrev A (c : F) : Submodule F L := (zpow_mul_mem_padic_int_iff d).maxGenEigenspace c

theorem generalized_eigenvector_mul (c e : F) (s : ℕ) : ∀ (m n : ℕ) (a b : L), m + n = s → ((zpow_mul_mem_padic_int_iff d - c • 1) ^ m) a = 0 → ((zpow_mul_mem_padic_int_iff d - e • 1) ^ n) b = 0 → ((zpow_mul_mem_padic_int_iff d - (c + e) • 1) ^ s) (a * b) = 0 := by
  induction s with
  | zero =>
    intro m n a b h ha _
    obtain rfl : m = 0 := by omega
    obtain rfl : a = 0 := ha
    simp
  | succ s ih =>
    intro m n a b h ha hb
    rcases m with _ | m
    · obtain rfl : a = 0 := ha
      simp
    rcases n with _ | n
    · obtain rfl : b = 0 := hb
      simp
    have e1 : (zpow_mul_mem_padic_int_iff d - (c + e) • 1 : Module.End F L) (a * b) = (zpow_mul_mem_padic_int_iff d - c • 1 : Module.End F L) a * b + a * (zpow_mul_mem_padic_int_iff d - e • 1 : Module.End F L) b := by
      show d (a * b) - (c + e) • (a * b) = (d a - c • a) * b + a * (d b - e • b)
      simp only [d.leibniz, smul_eq_mul, Algebra.smul_def, map_add]
      ring
    rw [pow_succ, Module.End.mul_apply, e1, map_add, ih m (n + 1) _ b (by omega) (by rw [← Module.End.mul_apply, ← pow_succ]; exact ha) hb,
      ih (m + 1) n a _ (by omega) ha (by rw [← Module.End.mul_apply, ← pow_succ]; exact hb), add_zero]

theorem mul_mem_add_weight {c e : F} {a b : L} (ha : a ∈ A d c) (hb : b ∈ A d e) : a * b ∈ A d (c + e) := by
  obtain ⟨m, ha⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ha
  obtain ⟨n, hb⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hb
  exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨_, generalized_eigenvector_mul d c e _ m n a b rfl ha hb⟩

theorem mem_zero_part_iff_eventually_killed {a : L} : a ∈ A d 0 ↔ ∃ n, (zpow_mul_mem_padic_int_iff d ^ n) a = 0 := by
  rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]

def ArithmeticProjectorData (F L : Type) [Field F] [Field L] [Algebra F L] : Prop := ∃ (K : IntermediateField F L) (t : L), Transcendental K t ∧ adjoin K {t} = ⊤

theorem polynomial_reduction_of_local_bounds {K : IntermediateField F L} {t : L} {S : Set L} (h : adjoin F S = ⊤) (hS : ∀ a ∈ S, a ∈ adjoin K {t}) : adjoin K {t} = ⊤ :=
  top_unique fun _ _ => (adjoin_le_iff (T := (adjoin K {t}).restrictScalars F)).2 hS (h.ge mem_top)

def local_bound_matrix_image : IntermediateField F L where
  carrier := {a | d a = 0}
  mul_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by
    show d (a * b) = 0
    rw [d.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by
    show d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := d.map_algebraMap
  inv_mem' := fun a (ha : d a = 0) => by
    show d a⁻¹ = 0
    rw [d.leibniz_inv, ha, smul_zero]

theorem dist_le_of_approximates_linear {k : Type} [Field k] [CharZero k] (p : k[X]) : ∃ q : k[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, map_add _ _ _⟩
  | monomial n c => exact ⟨monomial (n + 1) (c / (n + 1)), by rw [derivative_monomial_succ, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]⟩

theorem aeval_zero_of_universal_vanishing [CharZero F] {S : Set L} (top : adjoin F S = ⊤) (hS : ∀ a ∈ S, a ∈ A d 0) {x : L} (hx : x ∈ S) (has_deriv_at_linear_exp_action : d x ≠ 0) : ArithmeticProjectorData F L := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨s, s1, s2⟩ : ∃ s, d s ≠ 0 ∧ d (d s) = 0 := by
    obtain ⟨n, hn⟩ := (mem_zero_part_iff_eventually_killed d).1 (hS x hx)
    clear hx
    induction n generalizing x with
    | zero =>
      obtain rfl : x = 0 := hn
      exact (has_deriv_at_linear_exp_action (map_zero d)).elim
    | succ n ih =>
      by_cases q : d (d x) = 0
      · exact ⟨x, has_deriv_at_linear_exp_action, q⟩
      · exact ih q (by rwa [pow_succ] at hn)
  obtain ⟨t, dt⟩ : ∃ t, d t = 1 := ⟨s * (d s)⁻¹, by
    rw [d.leibniz, d.leibniz_inv, s2, smul_zero, smul_zero, zero_add, smul_eq_mul, inv_mul_cancel₀ s1]⟩
  obtain ⟨d', hd⟩ := up d (local_bound_matrix_image d) fun c => c.2
  refine ⟨local_bound_matrix_image d, t, fun h => one_ne_zero (dt.symm.trans ((hd t).symm.trans (uniform_matrix_estimate_of_arithmetic d' h))), polynomial_reduction_of_local_bounds top fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := (mem_zero_part_iff_eventually_killed d).1 (hS a ha)
  suffices h : ∃ p : (local_bound_matrix_image d)[X], aeval t p = a by
    obtain ⟨p, rfl⟩ := h
    exact algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ t)
  clear ha
  induction n generalizing a with
  | zero => exact ⟨0, (map_zero _).trans (Eq.symm hn)⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (d a) (by rwa [pow_succ] at hn)
    obtain ⟨q, rfl⟩ := dist_le_of_approximates_linear p
    have : d (a - aeval t q) = 0 := by rw [map_sub, ← hd (aeval t q), d'.map_aeval, hd, dt, hp, smul_eq_mul, mul_one, sub_self]
    refine ⟨q + C ⟨_, this⟩, ?_⟩
    rw [map_add, aeval_C]
    exact add_sub_cancel _ _

section weights
variable (l : F →+ ℚ)
def G (S : Set ℚ) : Submodule F L := ⨆ c ∈ l ⁻¹' S, A d c
def H (S : Set ℚ) (a : L) : Prop := ∃ q b, b ≠ 0 ∧ b ∈ G d l {q} ∧ a * b ∈ G d l {p | p - q ∈ S}
variable {d l} {S T U : Set ℚ} {a b : L}
theorem mem_group_of_padic_estimate {c : F} (h : l c ∈ S) (ha : a ∈ A d c) : a ∈ G d l S := (le_biSup (A d) (s := l ⁻¹' S) h) ha
theorem filtration_antitone (h : S ⊆ T) : G d l S ≤ G d l T := biSup_mono fun _ hc => h hc
theorem complementary_factors_mul_eq_eval (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) (ha : a ∈ G d l S) (hb : b ∈ G d l T) : a * b ∈ G d l U := by
  have h1 : ∀ c, l c ∈ S → ∀ a ∈ A d c, G d l T ≤ (G d l U).comap (LinearMap.mulLeft F a) := fun c hc a ha =>
    iSup₂_le fun e he b hb => mem_group_of_padic_estimate (by rw [map_add]; exact h _ hc _ he) (mul_mem_add_weight d ha hb)
  have h2 : G d l S ≤ (G d l U).comap (LinearMap.mulRight F b) := iSup₂_le fun c hc a ha => h1 c hc a ha hb
  exact h2 ha
theorem single_coordinate_evaluation : (1 : L) ∈ G d l {0} := mem_group_of_padic_estimate (map_zero l) ((mem_zero_part_iff_eventually_killed d).2 ⟨1, d.map_one_eq_zero⟩)
theorem normalized_action_eq_map (ha : a ∈ G d l S) : H d l S a := ⟨0, 1, one_ne_zero, single_coordinate_evaluation, by rw [mul_one]; exact filtration_antitone (fun p hp => by rwa [mem_ofPred_eq, sub_zero]) ha⟩
theorem support_bound_mul (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) (ha : H d l S a) (hb : H d l T b) : H d l U (a * b) := by
  obtain ⟨q, u, u0, hu, ha⟩ := ha
  obtain ⟨r, v, v0, wed_100, hb⟩ := hb
  refine ⟨q + r, u * v, mul_ne_zero u0 v0, complementary_factors_mul_eq_eval (by rintro _ rfl _ rfl; rfl) hu wed_100, ?_⟩
  rw [mul_mul_mul_comm]
  exact complementary_factors_mul_eq_eval (fun s hs t ht => by rw [mem_ofPred_eq, add_sub_add_comm]; exact h _ hs _ ht) ha hb
theorem chart_measure_add (ha : H d l S a) (hb : H d l S b) : H d l S (a + b) := by
  obtain ⟨q, u, u0, hu, ha⟩ := ha
  obtain ⟨r, v, v0, wed_100, hb⟩ := hb
  refine ⟨q + r, u * v, mul_ne_zero u0 v0, complementary_factors_mul_eq_eval (by rintro _ rfl _ rfl; rfl) hu wed_100, ?_⟩
  rw [add_mul, ← mul_assoc a, mul_left_comm b]
  refine add_mem (complementary_factors_mul_eq_eval ?_ ha wed_100) (complementary_factors_mul_eq_eval ?_ hu hb)
  · rintro s hs _ rfl
    rwa [mem_ofPred_eq, add_sub_add_right_eq_sub]
  · rintro _ rfl t ht
    rwa [mem_ofPred_eq, add_sub_add_left_eq_sub]
theorem inverse_has_negated_weight {k : ℚ} (ha : H d l {k} a) : H d l {-k} a⁻¹ := by
  by_cases a0 : a = 0
  · rw [a0, inv_zero]
    exact normalized_action_eq_map (zero_mem _)
  obtain ⟨q, u, u0, hu, ha⟩ := ha
  refine ⟨k + q, a * u, mul_ne_zero a0 u0, filtration_antitone (fun p hp => eq_add_of_sub_eq hp) ha, ?_⟩
  rw [inv_mul_cancel_left₀ a0]
  refine filtration_antitone ?_ hu
  rintro _ rfl
  exact sub_add_cancel_right _ _
theorem homogeneous_pow_1 {k : ℚ} (ha : H d l {k} a) (n : ℕ) : H d l {n * k} (a ^ n) := by
  induction n with
  | zero => simpa using normalized_action_eq_map (single_coordinate_evaluation (d := d) (l := l))
  | succ n ih =>
    rw [pow_succ]
    refine support_bound_mul ?_ ih ha
    rintro _ rfl _ rfl
    rw [mem_singleton_iff, Nat.cast_succ, add_one_mul]
theorem singleton_weight_zpow {k : ℚ} (ha : H d l {k} a) (n : ℤ) : H d l {n * k} (a ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using homogeneous_pow_1 ha m
  · simpa using inverse_has_negated_weight (homogeneous_pow_1 ha m)
theorem height_eq_chart_value : ¬ H d l {0}ᶜ 1 := by
  rintro ⟨q, u, u0, hu, h⟩
  rw [one_mul] at h
  refine u0 (Submodule.disjoint_def.1 ((zpow_mul_mem_padic_int_iff d).independent_maxGenEigenspace.disjoint_biSup_biSup (Disjoint.preimage l ?_)) u hu h)
  exact disjoint_singleton_left.2 fun e => e (sub_self q)
variable (d l) in
def matrix_submodule : IntermediateField F L where
  carrier := {a | H d l {0} a}
  mul_mem' := support_bound_mul (by rintro _ rfl _ rfl; exact add_zero _)
  add_mem' := chart_measure_add
  algebraMap_mem' := fun c => normalized_action_eq_map (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ single_coordinate_evaluation)
  inv_mem' := fun a ha => by simpa using inverse_has_negated_weight ha
theorem transcendental_of_nonzero_weight {g : ℚ} (symmetric_shear_conjugation : g ≠ 0) {t : L} (t0 : t ≠ 0) (ht : H d l {g} t) : Transcendental (matrix_submodule d l) t := by
  intro h
  obtain ⟨p, p0, e⟩ := h.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero t0)
  rw [aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, add_eq_zero_iff_eq_neg] at e
  have h1 : H d l {0}ᶜ (∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • t ^ (i + 1)) := by
    refine Finset.sum_induction _ _ (fun _ _ => chart_measure_add) (normalized_action_eq_map (zero_mem _)) fun i _ => ?_
    refine support_bound_mul (a := (p.coeff (i + 1) : L)) ?_ (p.coeff (i + 1)).2 (homogeneous_pow_1 ht (i + 1))
    rintro _ rfl _ rfl
    rw [zero_add]
    exact mul_ne_zero (Nat.cast_ne_zero.2 i.succ_ne_zero) symmetric_shear_conjugation
  have h2 := support_bound_mul (U := {0}ᶜ) (by rintro _ rfl t ht; rwa [zero_add]) (-p.coeff 0)⁻¹.2 h1
  have e2 : (((-p.coeff 0)⁻¹ : matrix_submodule d l) : L) * -(p.coeff 0 • (1 : L)) = 1 := by
    rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one]
    exact (map_mul (algebraMap (matrix_submodule d l) L) _ _).symm.trans (by rw [inv_mul_cancel₀ (neg_ne_zero.2 p0), map_one])
  rw [e, e2] at h2
  exact height_eq_chart_value h2
end weights

theorem tor [CharZero F] {S : Set L} (top : adjoin F S = ⊤) {Λ : Finset F} (hS : ∀ a ∈ S, a ∈ ⨆ c ∈ Λ, A d c) {c₀ : F} (hc : c₀ ∈ Λ) (c0 : c₀ ≠ 0) {x : L} (hx : x ∈ A d c₀) (x0 : x ≠ 0) :
    ArithmeticProjectorData F L := by
  obtain ⟨l', hl'⟩ : ∃ l' : Module.Dual ℚ F, l' c₀ ≠ 0 := not_forall.1 ((Module.forall_dual_apply_eq_zero_iff ℚ c₀).not.2 c0)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Λ l'
  obtain ⟨l, analytic_at_of_local_condition, hl⟩ : ∃ l : F →+ ℚ, l c₀ ≠ 0 ∧ ∀ c ∈ Λ, ∃ n : ℤ, (n : ℚ) = l c :=
    ⟨(N : ℤ) • l'.toAddMonoidHom, smul_ne_zero (nonZeroDivisors.coe_ne_zero N) hl', hN⟩
  let Γ : AddSubgroup ℤ :=
    { carrier := {n | ∃ a ≠ 0, H d l {(n : ℚ)} a}
      add_mem' := fun ⟨a, a0, ha⟩ ⟨b, exi_122, hb⟩ => ⟨a * b, mul_ne_zero a0 exi_122, support_bound_mul (by rintro _ rfl _ rfl; exact (Int.cast_add _ _).symm) ha hb⟩
      zero_mem' := ⟨1, one_ne_zero, by simpa using normalized_action_eq_map (single_coordinate_evaluation (d := d) (l := l))⟩
      neg_mem' := fun ⟨a, a0, ha⟩ => ⟨a⁻¹, inv_ne_zero a0, by simpa using inverse_has_negated_weight ha⟩ }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic Γ
  obtain ⟨t, t0, ht⟩ : g ∈ Γ := hg.ge (AddSubgroup.subset_closure rfl)
  have key : ∀ c ∈ Λ, ∀ a ∈ A d c, a ≠ 0 → ∃ k : ℤ, l c = k * g := fun c hc a ha a0 => by
    obtain ⟨n, hn⟩ := hl c hc
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hg.le (show n ∈ Γ from ⟨a, a0, normalized_action_eq_map (mem_group_of_padic_estimate hn.symm ha)⟩))
    exact ⟨k, by rw [← hn, smul_eq_mul, Int.cast_mul]⟩
  have symmetric_shear_conjugation : (g : ℚ) ≠ 0 := fun q => by
    obtain ⟨k, hk⟩ := key c₀ hc x hx x0
    exact analytic_at_of_local_condition (by rw [hk, q, mul_zero])
  refine ⟨matrix_submodule d l, t, transcendental_of_nonzero_weight symmetric_shear_conjugation t0 ht, polynomial_reduction_of_local_bounds top fun a ha => ?_⟩
  refine (iSup₂_le (a := ((adjoin (matrix_submodule d l) {t}).restrictScalars F).toSubalgebra.toSubmodule) fun c hc a ha => ?_) (hS a ha)
  by_cases a0 : a = 0
  · rw [a0]
    exact zero_mem _
  obtain ⟨k, hk⟩ := key c hc a ha a0
  have h1 : a * (t ^ k)⁻¹ ∈ matrix_submodule d l := support_bound_mul (by rintro _ rfl _ rfl; exact add_neg_cancel _) (normalized_action_eq_map (mem_group_of_padic_estimate (S := {(k * g : ℚ)}) hk ha)) (inverse_has_negated_weight (singleton_weight_zpow ht k))
  have h2 : a * (t ^ k)⁻¹ * t ^ k ∈ adjoin (matrix_submodule d l) {t} := mul_mem (IntermediateField.algebraMap_mem _ (⟨_, h1⟩ : matrix_submodule d l)) (zpow_mem (mem_adjoin_simple_self _ t) k)
  rwa [inv_mul_cancel_right₀ (zpow_ne_zero k t0)] at h2

theorem exists_quartic_duplication_matrix [CharZero F] [IsAlgClosed F] {ι : Type} [Fintype ι] (x : ι → L) (top : adjoin F (range x) = ⊤) (hx : ∀ i, d (x i) ∈ Submodule.span F (range x)) (h : ¬ ArithmeticProjectorData F L) (i : ι) :
    d (x i) = 0 := by
  classical
  have st : ∀ v ∈ Submodule.span F (range x), zpow_mul_mem_padic_int_iff d v ∈ Submodule.span F (range x) :=
    (Submodule.span_le (p := (Submodule.span F (range x)).comap (zpow_mul_mem_padic_int_iff d))).2 (range_subset_iff.2 hx)
  have fd : FiniteDimensional F (Submodule.span F (range x)) := FiniteDimensional.span_of_finite F (finite_range x)
  have mem : ∀ i, x i ∈ ⨆ c, A d c := fun i => by
    have le : (⊤ : Submodule F (Submodule.span F (range x))) ≤ (⨆ c, A d c).comap (Submodule.span F (range x)).subtype := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top ((zpow_mul_mem_padic_int_iff d).restrict st)]
      exact iSup_le fun c => ((zpow_mul_mem_padic_int_iff d).genEigenspace_restrict _ ⊤ c st).trans_le (Submodule.comap_mono (le_iSup (A d) c))
    exact le (x := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩) trivial
  by_contra has_deriv_at_linear_exp_action
  by_cases q : ∃ c ≠ 0, ∃ a ∈ A d c, a ≠ 0
  · obtain ⟨c, c0, a, ha, a0⟩ := q
    choose s hs using fun i => Submodule.mem_iSup_iff_exists_finset.1 (mem i)
    refine h (tor d top (Λ := insert c (Finset.univ.biUnion s)) ?_ (Finset.mem_insert_self _ _) c0 ha a0)
    rintro _ ⟨i, rfl⟩
    exact (biSup_mono (f := A d) fun c hc => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hc⟩)) (hs i)
  · refine h (aeval_zero_of_universal_vanishing d top ?_ ⟨i, rfl⟩ has_deriv_at_linear_exp_action)
    rintro _ ⟨i, rfl⟩
    refine (iSup_le (a := A d 0) fun c a ha => ?_) (mem i)
    by_cases c0 : c = 0
    · exact c0 ▸ ha
    · rw [show a = 0 from by_contra fun a0 => q ⟨c, c0, a, ha, a0⟩]
      exact zero_mem _

theorem isolate_weight_component [CharZero F] [IsAlgClosed F] {ι : Type} [Fintype ι] (ψ : ι → L) (μ : L) {i₀ : ι} (h0 : ψ i₀ ≠ 0) (top : adjoin F {a | ∃ i j, a = ψ i / ψ j} = ⊤)
    (hψ : ∀ i, d (ψ i) - μ * ψ i ∈ Submodule.span F (range ψ)) (h : ¬ ArithmeticProjectorData F L) : ∃ c : F, ∀ i, d (ψ i) - μ * ψ i = c • ψ i := by
  have st : ∀ v ∈ Submodule.span F (range ψ), (zpow_mul_mem_padic_int_iff d - LinearMap.mulLeft F μ) v ∈ Submodule.span F (range ψ) :=
    (Submodule.span_le (p := (Submodule.span F (range ψ)).comap (zpow_mul_mem_padic_int_iff d - LinearMap.mulLeft F μ))).2 (range_subset_iff.2 hψ)
  have fd : FiniteDimensional F (Submodule.span F (range ψ)) := FiniteDimensional.span_of_finite F (finite_range ψ)
  have mul_le_small_rpow : Nontrivial (Submodule.span F (range ψ)) := ⟨⟨⟨_, Submodule.subset_span ⟨i₀, rfl⟩⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((zpow_mul_mem_padic_int_iff d - LinearMap.mulLeft F μ).restrict st)
  obtain ⟨v, wed_100⟩ := hc.exists_hasEigenvector
  obtain ⟨φ, base_change_morphism, e⟩ : ∃ φ : L, φ ≠ 0 ∧ d φ - μ * φ = c • φ := ⟨v, fun q => wed_100.2 (Subtype.ext q), congrArg Subtype.val wed_100.apply_eq_smul⟩
  have dq : ∀ a, d (a * φ⁻¹) = (d a - μ * a - c • a) * φ⁻¹ := fun a => by
    rw [d.leibniz, d.leibniz_inv, eq_add_of_sub_eq e]
    simp only [smul_eq_mul, Algebra.smul_def]
    field_simp
    ring
  have le : Submodule.span F (range ψ) ≤ (Submodule.span F (range fun i => ψ i * φ⁻¹)).comap (LinearMap.mulRight F φ⁻¹) :=
    Submodule.span_le.2 (range_subset_iff.2 fun i => Submodule.subset_span (s := range fun i => ψ i * φ⁻¹) ⟨i, rfl⟩)
  have := exists_quartic_duplication_matrix d (fun i => ψ i * φ⁻¹) (top_unique (top.ge.trans (adjoin_le_iff.2 ?_))) (fun i => ?_) h
  · exact ⟨c, fun i => sub_eq_zero.1 ((mul_eq_zero.1 ((dq _).symm.trans (this i))).resolve_right (inv_ne_zero base_change_morphism))⟩
  · rintro _ ⟨i, j, rfl⟩
    rw [← mul_div_mul_right _ _ (inv_ne_zero base_change_morphism)]
    exact div_mem (subset_adjoin F _ ⟨i, rfl⟩) (subset_adjoin F _ ⟨j, rfl⟩)
  · rw [dq]
    exact le (sub_mem (hψ i) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))

theorem scalar_of_preserves_annihilator {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra k F] [Algebra k L] [IsScalarTower k F L] [IsAlgClosed F] [Algebra.IsAlgebraic k F] (j : K →ₐ[k] L)
    (fr : adjoin F (range j) = ⊤) {r : ℕ} {ψ : Fin r → K} {B : Matrix (Fin r) (Fin r) k} {μ : K} {δ : Derivation k K K} (li : LinearIndependent F (j ∘ ψ))
    (top : adjoin k {a | ∃ i j, a = ψ i / ψ j} = ⊤) (hδ : ∀ i, δ (ψ i) = ∑ j, B i j • ψ j + μ * ψ i) {d₁ : Derivation k L L} (hd₁ : ∀ a, d₁ (j a) = j (δ a)) (h : ¬ ArithmeticProjectorData F L) :
    ∃ c : k, B = Matrix.scalar _ c := by
  rcases isEmpty_or_nonempty (Fin r) with e | ⟨⟨i₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨d, hd⟩ := up d₁ F fun c => uniform_matrix_estimate_of_arithmetic d₁ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have e : ∀ i, d (j (ψ i)) - j μ * j (ψ i) = ∑ l, algebraMap k F (B i l) • j (ψ l) := fun i => by
    rw [hd, hd₁, hδ, map_add, map_mul, add_sub_cancel_right, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, j.commutes, ← IsScalarTower.algebraMap_apply]
  have top' : adjoin F {a | ∃ i l, a = (j ∘ ψ) i / (j ∘ ψ) l} = ⊤ := by
    refine top_unique (fr.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => ?_)))
    refine (adjoin_le_iff (T := ((adjoin F {a | ∃ i l, a = (j ∘ ψ) i / (j ∘ ψ) l}).restrictScalars k).comap j)).2 ?_ (top.ge (mem_top : a ∈ _))
    rintro _ ⟨i, l, rfl⟩
    exact subset_adjoin F {a | ∃ i l, a = (j ∘ ψ) i / (j ∘ ψ) l} ⟨i, l, map_div₀ j _ _⟩
  obtain ⟨c, hc⟩ := isolate_weight_component d (j ∘ ψ) (j μ) (li.ne_zero i₀) top' (fun i => by
    rw [Function.comp_apply, e]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)) h
  have hB : ∀ i l, algebraMap k F (B i l) = if i = l then c else 0 := fun i l => by
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun l => algebraMap k F (B i l) - if i = l then c else 0) ?_ l)
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 ((e i).symm.trans (hc i))
  refine ⟨B i₀ i₀, Matrix.ext fun i l => (algebraMap k F).injective ?_⟩
  rw [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite (algebraMap k F), hB, hB, map_zero]
  simp

end UniformBounds_1.IntermediateAlgebras
