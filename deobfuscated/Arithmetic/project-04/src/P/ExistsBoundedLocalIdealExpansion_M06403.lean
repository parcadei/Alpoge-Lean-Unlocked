module
public import P.IntermediateValuationCondition_M26827
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField

namespace intermediate_field_valuation_restriction

section analytic_regularity_hypothesis_2
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def adjoin_relation (t r : K) : Prop := ∃ p : k[X], r = aeval t p

def local_value_condition (t r : K) : Prop :=
  ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ r = aeval t a / aeval t b

variable {k}

theorem finset_sum_closed {ι : Type} (P : K → Prop) (h0 : P 0) (log_height_add_le_of_finrank_le : ∀ x y, P x → P y → P (x + y))
    (s : Finset ι) (f : ι → K) (hf : ∀ i, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact log_height_add_le_of_finrank_le _ _ (hf a) ih

theorem aeval_mem_intermediate_field (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ := by
  rw [← AdjoinSimple.coe_aeval_gen_apply]; exact SetLike.coe_mem _

theorem zpow_mem_adjoin (t : K) (z : ℤ) : t ^ z ∈ k⟮t⟯ := by
  have := (AdjoinSimple.gen k t ^ z).2
  rwa [← IntermediateField.algebraMap_apply, map_zpow₀, IntermediateField.algebraMap_apply,
    AdjoinSimple.coe_gen] at this

theorem rational_eval_of_projective_valuation {t : K} (ht : Transcendental k t) {b : k[X]} (hb : b ≠ 0) : aeval t b ≠ 0 :=
  fun h => hb (transcendental_iff.mp ht b h)

theorem derivation_ne_zero_of_transcendental_1 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  simpa using rational_eval_of_projective_valuation ht (X_ne_zero (R := k))

theorem int_aeval_injective_of_algebraic_independent {t : K} (ht : Transcendental k t) {f g : k[X]} (h : aeval t f = aeval t g) : f = g :=
  sub_eq_zero.mp (transcendental_iff.mp ht _ (by rw [map_sub, h, sub_self]))

theorem adjoin_relation.pow_mul_mem_of_span_mul_le {t r : K} (h : adjoin_relation k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨p, rfl⟩ := h; exact aeval_mem_intermediate_field t p

theorem local_value_condition.pow_mul_mem_of_span_mul_le {t r : K} (h : local_value_condition k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨a, b, -, -, rfl⟩ := h; exact div_mem (aeval_mem_intermediate_field t a) (aeval_mem_intermediate_field t b)

theorem adjoin_relation.exists_bounded_local_ideal_expansion (t : K) : adjoin_relation k t 0 := ⟨0, by simp⟩

theorem adjoin_relation.add {t x y : K} (hx : adjoin_relation k t x) (hy : adjoin_relation k t y) : adjoin_relation k t (x + y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, by rw [map_add]⟩

theorem adjoin_relation.mul {t x y : K} (hx : adjoin_relation k t x) (hy : adjoin_relation k t y) : adjoin_relation k t (x * y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, by rw [map_mul]⟩

theorem local_value_condition.exists_bounded_local_ideal_expansion (t : K) : local_value_condition k t 0 := ⟨0, 1, one_ne_zero, by simp, by simp⟩

theorem local_value_condition.add {t : K} (ht : Transcendental k t) {x y : K} (hx : local_value_condition k t x)
    (hy : local_value_condition k t y) : local_value_condition k t (x + y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * b' + a' * b, b * b', mul_ne_zero hb hb', ?_, ?_⟩
  · rw [natDegree_mul hb hb']
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  · rw [div_add_div _ _ (rational_eval_of_projective_valuation ht hb) (rational_eval_of_projective_valuation ht hb')]
    simp only [map_add, map_mul]; ring

theorem local_value_condition.mul {t x y : K} (hx : local_value_condition k t x) (hy : local_value_condition k t y) : local_value_condition k t (x * y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  rw [natDegree_mul hb hb']; exact natDegree_mul_le.trans (by omega)

theorem normalized_eval_local_value (t : K) {p : k[X]} {e : ℤ} (h : (p.natDegree : ℤ) ≤ e) :
    local_value_condition k t (aeval t p * t ^ (-e)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e)
  refine ⟨p, X ^ n, pow_ne_zero _ X_ne_zero, by rw [natDegree_X_pow]; omega, ?_⟩
  rw [zpow_neg, zpow_natCast, map_pow, aeval_X, div_eq_mul_inv]

theorem local_value_zpow_of_nonpos (t : K) {e : ℤ} (h : e ≤ 0) : local_value_condition k t (t ^ e) := by
  simpa using normalized_eval_local_value (k := k) t (p := 1) (e := -e)
    (by simp only [natDegree_one, Nat.cast_zero]; omega)

theorem nat_degree_le_of_local_value {t : K} (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) {e : ℤ}
    (h : local_value_condition k t (aeval t p * t ^ (-e))) : (p.natDegree : ℤ) ≤ e := by
  obtain ⟨a, b, hb, hab, he⟩ := h
  have hb' := rational_eval_of_projective_valuation ht hb
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  have key : ∀ n₁ n₂ : ℕ, p * X ^ n₂ * b = a * X ^ n₁ → (p.natDegree : ℤ) ≤ n₁ - n₂ := by
    intro n₁ n₂ hpa
    have h1 := congrArg natDegree hpa
    rw [natDegree_mul (mul_ne_zero hp (pow_ne_zero _ X_ne_zero)) hb,
      natDegree_mul hp (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at h1
    have h2 : (a * X ^ n₁).natDegree ≤ a.natDegree + n₁ :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow])
    omega
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · have := key n 0 (int_aeval_injective_of_algebraic_independent ht ?_)
    · simpa using this
    rw [zpow_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he
  · have := key 0 n (int_aeval_injective_of_algebraic_independent ht ?_)
    · simpa using this
    rw [neg_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he

end analytic_regularity_hypothesis_2

section Basis
variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}

theorem valuation_domain_mul_mem {x y : K} (hx : x ∈ valuation_neighborhood_1 k K t) (hy : y ∈ valuation_neighborhood_1 k K t) : x * y ∈ valuation_neighborhood_1 k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem valuation_subring_mul_mem {x y : K} (hx : x ∈ valuation_parameter_set k K t) (hy : y ∈ valuation_parameter_set k K t) : x * y ∈ valuation_parameter_set k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem one_mem_valuation_lattice : (1 : K) ∈ valuation_neighborhood_1 k K t := fun O _ _ => one_mem O

theorem one_mem_valuation_intersection : (1 : K) ∈ valuation_parameter_set k K t := fun O _ _ => one_mem O

theorem parameter_mem_valuation_lattice : t ∈ valuation_neighborhood_1 k K t := fun _ _ ht => ht

theorem constant_of_everywhere_integral (hC : constant_of_mem_all_valuation_subrings) (hK : RegularFunctionField k K) {x : K} (hf : x ∈ valuation_neighborhood_1 k K t)
    (hi : x ∈ valuation_parameter_set k K t) : x ∈ Set.range (algebraMap k K) :=
  hC k K hK x fun O hO => by
    by_cases ht : t ∈ O
    exacts [hf O hO ht, hi O hO ht]

omit [DecidableEq ι] in
theorem polynomial_span_iff_adjoin_span (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → K, (∀ l, adjoin_relation k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨fun l => aeval t (p l), fun l => ⟨p l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose p hp using hr
    exact ⟨p, Finset.sum_congr rfl fun l _ => by rw [hp l]⟩

omit [DecidableEq ι] in
theorem rational_span_iff_local_span (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
    ∃ r : ι → K, (∀ l, local_value_condition k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩; exact ⟨_, fun l => ⟨a l, b l, hb l, hab l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose a b hb hab hr using hr
    exact ⟨a, b, hb, hab, Finset.sum_congr rfl fun l _ => by rw [hr l]⟩

theorem transfer (P : K → Prop) (h0 : P 0) (log_height_add_le_of_finrank_le : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) {v v' w : ι → K} (l₀ : ι) (hw : ∀ l, P (w l))
    (wed_100 : ∀ l, v l = v' l + w l * v' l₀) {x : K} (hx : ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v l) :
    ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v' l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨fun l => r l + if l = l₀ then ∑ j, r j * w j else 0, fun l => log_height_add_le_of_finrank_le _ _ (hr l) ?_, ?_⟩
  · split_ifs
    exacts [finset_sum_closed P h0 log_height_add_le_of_finrank_le _ _ fun j => hmul _ _ (hr j) (hw j), h0]
  · simp only [wed_100, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] in
theorem local_approximation_of_place_bounds {ω : ι → K} (hω : LinearIndependent k⟮t⟯ ω) (g : ι → K) (hg : ∀ l, g l ∈ k⟮t⟯)
    (h : ∑ l, g l * ω l = 0) (l : ι) : g l = 0 := by
  have := Fintype.linearIndependent_iff.mp hω (fun l => ⟨g l, hg l⟩) (by simpa [smul_def] using h) l
  simpa using congrArg (fun x : k⟮t⟯ => (x : K)) this

theorem linear_combination_closed (P : K → Prop) (h0 : P 0) (log_height_add_le_of_finrank_le : ∀ x y, P x → P y → P (x + y))
    (hmem : ∀ r, P r → r ∈ k⟮t⟯) (b : Module.Basis ι k⟮t⟯ K) {e : ι → K} (he : ∀ i, e i ≠ 0)
    (hem : ∀ i, e i ∈ k⟮t⟯) {x : K}
    (hx : ∀ i, ∃ r : ι → K, (∀ j, P (r j)) ∧ x * (b i * e i) = ∑ j, r j * (b j * e j)) :
    P (Algebra.trace k⟮t⟯ K x) := by
  rw [Algebra.trace_eq_matrix_trace b x, Matrix.trace, coe_sum]
  refine finset_sum_closed P h0 log_height_add_le_of_finrank_le _ _ fun i => ?_
  obtain ⟨r, hr, hxr⟩ := hx i
  have five_dimensional_bracket := he i
  let g : ι → k⟮t⟯ := fun j => ⟨r j * e j / e i, div_mem (mul_mem (hmem _ (hr j)) (hem j)) (hem i)⟩
  have hsum : x * b i = b.equivFun.symm g := by
    rw [Module.Basis.equivFun_symm_apply]
    apply mul_right_cancel₀ five_dimensional_bracket
    rw [mul_assoc, hxr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_def, smul_eq_mul]
    simp only [g]
    field_simp
  have h_loc_10914 : b.repr (x * b i) i = g i := by
    rw [← Module.Basis.equivFun_apply, hsum, LinearEquiv.apply_symm_apply]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h_loc_10914, g]
  rw [mul_div_cancel_right₀ _ five_dimensional_bracket]; exact hr i

variable {ω : ι → K} {d : ι → ℤ}

omit [DecidableEq ι] in
theorem exists_rational_basis_expansion (hω : WeightedLatticeBasis k K t ω d) (x : K) :
    x ∈ valuation_neighborhood_1 k K t ↔ ∃ r : ι → K, (∀ l, adjoin_relation k t (r l)) ∧ x = ∑ l, r l * ω l := by
  rw [hω.fin, polynomial_span_iff_adjoin_span]

omit [DecidableEq ι] in
theorem exists_fraction_sum_iff_ratfunc (hω : WeightedLatticeBasis k K t ω d) (x : K) :
    x ∈ valuation_parameter_set k K t ↔ ∃ r : ι → K, (∀ l, local_value_condition k t (r l)) ∧ x = ∑ l, r l * (ω l * t ^ (-d l)) := by
  rw [hω.inf, rational_span_iff_local_span]

theorem weighted_basis_mem (hω : WeightedLatticeBasis k K t ω d) (l : ι) : ω l ∈ valuation_neighborhood_1 k K t :=
  (exists_rational_basis_expansion hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩], by simp [ite_mul]⟩

theorem normalized_basis_mem_valuation_ring (hω : WeightedLatticeBasis k K t ω d) (l : ι) : ω l * t ^ (-d l) ∈ valuation_parameter_set k K t :=
  (exists_fraction_sum_iff_ratfunc hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, 1, one_ne_zero, le_rfl, by simp⟩, local_value_condition.exists_bounded_local_ideal_expansion t], by simp [ite_mul]⟩

theorem mem_lattice_of_local_value (hω : WeightedLatticeBasis k K t ω d) {r : K} (hr : local_value_condition k t r) :
    r ∈ valuation_parameter_set k K t := by
  obtain ⟨s, hs, h1⟩ := (exists_fraction_sum_iff_ratfunc hω 1).1 one_mem_valuation_intersection
  refine (exists_fraction_sum_iff_ratfunc hω r).2 ⟨fun l => r * s l, fun l => hr.mul (hs l), ?_⟩
  calc r = r * 1 := (mul_one r).symm
    _ = _ := by rw [h1, Finset.mul_sum]; simp only [mul_assoc]

theorem nonpositive_weight_basis_constant (hC : constant_of_mem_all_valuation_subrings) (hK : RegularFunctionField k K) (ht : Transcendental k t)
    (hω : WeightedLatticeBasis k K t ω d) {l : ι} (hl : d l ≤ 0) :
    d l = 0 ∧ ∃ c : k, c ≠ 0 ∧ ω l = algebraMap k K c := by
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  have shift : ∀ e : ℤ, e ≤ 0 → t ^ e * (ω l * t ^ (-d l)) ∈ valuation_parameter_set k K t := fun e he =>
    valuation_subring_mul_mem (mem_lattice_of_local_value hω (local_value_zpow_of_nonpos t he)) (normalized_basis_mem_valuation_ring hω l)
  have hmem := shift (d l) hl
  rw [mul_left_comm, ← zpow_add₀ exc_101, add_neg_cancel, zpow_zero, mul_one] at hmem
  obtain ⟨c, hc⟩ := constant_of_everywhere_integral hC hK (weighted_basis_mem hω l) hmem
  have eva_108 := hω.indep.ne_zero l
  have hc0 : c ≠ 0 := by rintro rfl; exact eva_108 (by rw [← hc, map_zero])
  refine ⟨?_, c, hc0, hc.symm⟩
  by_contra hd
  have h_loc_11548 := shift (d l + 1) (by omega)
  rw [mul_left_comm, ← zpow_add₀ exc_101, show d l + 1 + -d l = 1 by ring, zpow_one] at h_loc_11548
  obtain ⟨e, he⟩ := constant_of_everywhere_integral hC hK (valuation_domain_mul_mem (weighted_basis_mem hω l) parameter_mem_valuation_lattice) h_loc_11548
  have : t = algebraMap k K (e / c) := by
    rw [map_div₀, he, hc]; field_simp
  exact ht (by rw [this]; exact isAlgebraic_algebraMap _)

theorem nonpositive_weight_unique (hC : constant_of_mem_all_valuation_subrings) (hK : RegularFunctionField k K) (ht : Transcendental k t)
    (hω : WeightedLatticeBasis k K t ω d) {l₁ l₂ : ι} (h₁ : d l₁ ≤ 0) (h₂ : d l₂ ≤ 0) : l₁ = l₂ := by
  by_contra eva_108
  obtain ⟨-, c₁, hc₁, e₁⟩ := nonpositive_weight_basis_constant hC hK ht hω h₁
  obtain ⟨-, c₂, hc₂, e₂⟩ := nonpositive_weight_basis_constant hC hK ht hω h₂
  have := local_approximation_of_place_bounds hω.indep
    (fun l => (if l = l₁ then algebraMap k K c₂ else 0) + (if l = l₂ then -algebraMap k K c₁ else 0))
    (fun l => add_mem (by split_ifs; exacts [IntermediateField.algebraMap_mem _ _, zero_mem _])
      (by split_ifs; exacts [neg_mem (IntermediateField.algebraMap_mem _ _), zero_mem _]))
    (by simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, e₁, e₂]; ring) l₁
  simp [eva_108] at this
  exact hc₂ this

theorem exists_nonpositive_weight (ht : Transcendental k t) (hω : WeightedLatticeBasis k K t ω d) : ∃ l, d l ≤ 0 := by
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  obtain ⟨r, hr, h1⟩ := (exists_rational_basis_expansion hω 1).1 one_mem_valuation_lattice
  obtain ⟨s, hs, h_loc_21736⟩ := (exists_fraction_sum_iff_ratfunc hω 1).1 one_mem_valuation_intersection
  have hg := local_approximation_of_place_bounds hω.indep (fun l => r l - s l * t ^ (-d l))
    (fun l => sub_mem (hr l).pow_mul_mem_of_span_mul_le (mul_mem (hs l).pow_mul_mem_of_span_mul_le (zpow_mem_adjoin t _))) (by
      show ∑ l, (r l - s l * t ^ (-d l)) * ω l = 0
      have : ∑ l, (r l - s l * t ^ (-d l)) * ω l = (∑ l, r l * ω l) - ∑ l, s l * (ω l * t ^ (-d l)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← h1, ← h_loc_21736, sub_self])
  have hr0 : ∀ l, r l = 0 := by
    intro l
    obtain ⟨p, hp⟩ := hr l
    by_contra eva_108
    have hp0 : p ≠ 0 := by rintro rfl; exact eva_108 (by simp [hp])
    have hb : local_value_condition k t (aeval t p * t ^ (-(-d l))) := by
      rw [neg_neg, ← hp, sub_eq_zero.mp (hg l), mul_assoc, ← zpow_add₀ (derivation_ne_zero_of_transcendental_1 ht),
        neg_add_cancel, zpow_zero, mul_one]
      exact hs l
    have := nat_degree_le_of_local_value ht hp0 hb
    have := hneg l
    omega
  exact one_ne_zero (h1.trans (by simp [hr0]))

theorem exists_planar_distance_representation [CharZero k] (hC : constant_of_mem_all_valuation_subrings) (hK : RegularFunctionField k K) (ht : Transcendental k t)
    (hω : WeightedLatticeBasis k K t ω d) : ∃ (ω' : ι → K) (l₀ : ι), NormalizedWeightedFamily k K t ω' d l₀ := by
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  obtain ⟨l₀, hl₀⟩ := exists_nonpositive_weight ht hω
  obtain ⟨hd₀, c, hc, hωc⟩ := nonpositive_weight_basis_constant hC hK ht hω hl₀
  have hpos : ∀ l, l ≠ l₀ → 0 < d l := fun l hl => by
    by_contra h; exact hl (nonpositive_weight_unique hC hK ht hω (by omega) hl₀)
  have house_nonneg_1 : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = l₀
    · rw [hl, hd₀]
    · exact (hpos l hl).le
  let b := Module.Basis.mk hω.indep hω.span.ge
  have := Module.Free.of_basis b
  have trace_bound_of_entry_bounds : ∀ l, ∃ q : k[X], (Algebra.trace k⟮t⟯ K (ω l) : K) = aeval t q ∧ (q.natDegree : ℤ) ≤ d l := by
    intro l
    obtain ⟨q, hq⟩ : adjoin_relation k t (Algebra.trace k⟮t⟯ K (ω l)) := by
      refine linear_combination_closed (adjoin_relation k t) (adjoin_relation.exists_bounded_local_ideal_expansion t) (fun _ _ => adjoin_relation.add) (fun _ h => h.pow_mul_mem_of_span_mul_le) b
        (e := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_mem _) fun i => ?_
      obtain ⟨r, hr, hx⟩ := (exists_rational_basis_expansion hω _).1 (valuation_domain_mul_mem (weighted_basis_mem hω l) (weighted_basis_mem hω i))
      exact ⟨r, hr, by simpa [b] using hx⟩
    refine ⟨q, hq, ?_⟩
    by_cases tan_101 : q = 0
    · simp [tan_101, house_nonneg_1 l]
    refine nat_degree_le_of_local_value ht tan_101 ?_
    have hT : ω l * t ^ (-d l) = (⟨t ^ (-d l), zpow_mem_adjoin t _⟩ : k⟮t⟯) • ω l := by
      rw [smul_def, smul_eq_mul, mul_comm]
    have := linear_combination_closed (local_value_condition k t) (local_value_condition.exists_bounded_local_ideal_expansion t) (fun _ _ => local_value_condition.add ht)
      (fun _ h => h.pow_mul_mem_of_span_mul_le) b (e := fun j => t ^ (-d j)) (fun _ => zpow_ne_zero _ exc_101)
      (fun _ => zpow_mem_adjoin t _) (x := ω l * t ^ (-d l)) fun i => by
        obtain ⟨r, hr, hx⟩ := (exists_fraction_sum_iff_ratfunc hω _).1 (valuation_subring_mul_mem (normalized_basis_mem_valuation_ring hω l) (normalized_basis_mem_valuation_ring hω i))
        exact ⟨r, hr, by simpa [b] using hx⟩
    rw [hT, map_smul, smul_eq_mul] at this
    have e : ((⟨t ^ (-d l), zpow_mem_adjoin t _⟩ * Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) =
        t ^ (-d l) * aeval t q := by rw [← hq]; rfl
    rw [e, mul_comm] at this; exact this
  choose q hq h_loc_3709 using trace_bound_of_entry_bounds
  have : Nonempty ι := ⟨l₀⟩
  let u : ι → k[X] := fun l => if l = l₀ then C (c - 1) else C ((Fintype.card ι : k)⁻¹) * q l
  have hud : ∀ l, ((u l).natDegree : ℤ) ≤ d l := by
    intro l
    by_cases hl : l = l₀
    · simp only [u, hl, ↓reduceIte, natDegree_C, Nat.cast_zero, hd₀, le_refl]
    · simp only [u, hl, ↓reduceIte]; exact (Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (h_loc_3709 l)
  let ω' : ι → K := fun l => ω l - aeval t (u l)
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hc
  have h_loc_15617 : ω' l₀ = 1 := by simp [ω', u, hωc]
  have hrel : ∀ l, ω l = ω' l + aeval t (u l) * ω' l₀ := by
    intro l; rw [h_loc_15617, mul_one]; simp [ω']
  have h_loc_22248 : ∀ l, ω' l = ω l + aeval t (C (-c⁻¹) * u l) * ω l₀ := by
    intro l; simp only [ω', hωc, map_mul, aeval_C, map_neg, map_inv₀]; field_simp; ring
  have hlo_136 : ⊤ ≤ Submodule.span k⟮t⟯ (Set.range ω') := by
    rw [← hω.span, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [hrel l]
    refine add_mem (Submodule.subset_span ⟨l, rfl⟩) ?_
    have : aeval t (u l) * ω' l₀ = (⟨aeval t (u l), aeval_mem_intermediate_field t _⟩ : k⟮t⟯) • ω' l₀ := by
      rw [smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l₀, rfl⟩)
  have hindep : LinearIndependent k⟮t⟯ ω' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hlo_136 (Module.finrank_eq_card_basis b).symm
  have hfin : ∀ x, x ∈ valuation_neighborhood_1 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω' l := by
    intro x
    rw [polynomial_span_iff_adjoin_span, exists_rational_basis_expansion hω]
    exact ⟨transfer (adjoin_relation k t) (adjoin_relation.exists_bounded_local_ideal_expansion t) (fun _ _ => adjoin_relation.add) (fun _ _ => adjoin_relation.mul) l₀
        (fun l => ⟨u l, rfl⟩) hrel,
      transfer (adjoin_relation k t) (adjoin_relation.exists_bounded_local_ideal_expansion t) (fun _ _ => adjoin_relation.add) (fun _ _ => adjoin_relation.mul) l₀
        (fun l => ⟨_, rfl⟩) h_loc_22248⟩
  have hinf : ∀ x, x ∈ valuation_parameter_set k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * (ω' l * t ^ (-d l)) := by
    intro x
    rw [rational_span_iff_local_span, exists_fraction_sum_iff_ratfunc hω]
    constructor
    · refine transfer (local_value_condition k t) (local_value_condition.exists_bounded_local_ideal_expansion t) (fun _ _ => local_value_condition.add ht) (fun _ _ => local_value_condition.mul)
        l₀ (w := fun l => aeval t (u l) * t ^ (-d l)) (fun l => normalized_eval_local_value t (hud l)) fun l => ?_
      rw [hrel l, hd₀, h_loc_15617, neg_zero, zpow_zero]; ring
    · refine transfer (local_value_condition k t) (local_value_condition.exists_bounded_local_ideal_expansion t) (fun _ _ => local_value_condition.add ht) (fun _ _ => local_value_condition.mul)
        l₀ (w := fun l => aeval t (C (-c⁻¹) * u l) * t ^ (-d l))
        (fun l => normalized_eval_local_value t ((Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (hud l)))
        fun l => ?_
      rw [h_loc_22248 l, hd₀, neg_zero, zpow_zero]; ring
  refine ⟨ω', l₀, ⟨⟨hindep, top_le_iff.mp hlo_136, hfin, hinf⟩, h_loc_15617, hd₀, hpos, fun l hl => ?_⟩⟩
  have hn : ((Fintype.card ι : ℕ) : k⟮t⟯) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap k⟮t⟯ K) h
    rw [map_natCast, map_zero] at h'
    have : ((Fintype.card ι : ℕ) : k) = 0 := (algebraMap k K).injective (by rw [map_natCast, map_zero]; exact h')
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp this)
  have hu : aeval t (u l) = algebraMap k⟮t⟯ K (Algebra.trace k⟮t⟯ K (ω l) / (Fintype.card ι : k⟮t⟯)) := by
    rw [map_div₀, map_natCast, IntermediateField.algebraMap_apply, hq l]
    simp only [u, hl, ↓reduceIte, map_mul, aeval_C, map_inv₀, map_natCast]
    ring
  show Algebra.trace k⟮t⟯ K (ω l - aeval t (u l)) = 0
  rw [hu, map_sub, Algebra.trace_algebraMap, Module.finrank_eq_card_basis b, nsmul_eq_mul,
    mul_div_cancel₀ _ hn, sub_self]

end Basis

end intermediate_field_valuation_restriction

open intermediate_field_valuation_restriction in
theorem valuation_restriction_condition_holds_4 : intermediate_field_valuation_restriction := by
  intro hC k K _ _ _ _ hK t ht m ω d hω
  obtain ⟨ω', l₀, h⟩ := exists_planar_distance_representation hC hK ht hω
  exact ⟨ω', d, l₀, h⟩

end w_arith.tower_pairing_criterion
