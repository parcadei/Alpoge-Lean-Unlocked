import P.DerivationEmbeddingInvariance_M29818
set_option autoImplicit false

namespace UniformPoints_1.ValuedFieldMatrices.C
open UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

section
variable {K L : Type} [Field K] [Field L] {O : ValuationSubring K} {π π' : K}
theorem commuting_span_involution_bound (φ : K →+* L) (O : ValuationSubring L) (a b : K) :
    (O.comap φ).valuation a ≤ (O.comap φ).valuation b ↔ O.valuation (φ a) ≤ O.valuation (φ b) :=
  Valuation.isEquiv_of_val_le_one (v := (O.comap φ).valuation) (v' := O.valuation.comap φ) (fun x => by
    rw [Valuation.comap_apply, O.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl) a b
theorem valuation_eq_of_uniformization (a : siegel_uniformization_1 O π) (b : siegel_uniformization_1 O π') : O.valuation π = O.valuation π' := (b.2.2 _ a.2.1).antisymm (a.2.2 _ b.2.1)
theorem valuation_of_independent_coordinates (d : IsDiscreteValuationRing O) : ∃ π, siegel_uniformization_1 O π ∧ ∀ a ≠ 0, a ∈ O → ∃ e : ℕ, O.valuation a = O.valuation π ^ e := by
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have l := (O.valuation_lt_one_iff π).1 i.not_isUnit
  have h : ∀ a ≠ 0, a ∈ O → ∃ e : ℕ, O.valuation a = O.valuation π ^ e := fun a n m => by
    obtain ⟨e, u, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨a, m⟩) (fun z => n (congrArg Subtype.val z)) i
    exact ⟨e, by rw [show a = (u : O) * (π : K) ^ e from congrArg Subtype.val q, map_mul, O.valuation_unit, one_mul, map_pow]⟩
  refine ⟨π, ⟨fun z => i.ne_zero (Subtype.ext z), l, fun a q => ?_⟩, h⟩
  by_cases n : a = 0
  · simp [n]
  obtain ⟨e, r⟩ := h a n ((O.valuation_le_one_iff a).1 q.le)
  exact r.trans_le (pow_le_of_le_one zero_le l.le fun z => q.ne (by rw [r, z, pow_zero]))
theorem field_tower_derivation_property_of_uniformity (u : siegel_uniformization_1 O π) {a b : K} (h : O.valuation a < O.valuation b) : O.valuation a ≤ O.valuation (π * b) := by
  have p := zero_le.trans_lt h
  have := u.2.2 (a / b) (by rwa [map_div₀, div_lt_one₀ p])
  rwa [map_div₀, div_le_iff₀ p, ← map_mul] at this
end
theorem mul_le_small_rpow {K L : Type} [Field K] [Field L] (φ : K →+* L) {U : ValuationSubring L} {π : K} (u : siegel_uniformization_1 (U.comap φ) π) :
    U.valuation (φ π) < 1 ∧ ¬ ∀ a, φ a ∈ U := ⟨by simpa using mt (commuting_span_involution_bound φ U 1 π).2 (by simpa using u.2.1), fun t => by
  have := ((U.comap φ).valuation_le_one_iff π⁻¹).2 (t _)
  rw [map_inv₀, inv_le_one₀ ((U.comap φ).valuation.pos_iff.2 u.1)] at this
  exact this.not_gt u.2.1⟩
theorem is_algebraic_of_mem_adjoin_1 (m μ : ℕ) : m ⌈/⌉ μ ≤ m := μ.eq_zero_or_pos.elim (fun z => by simp [z]) fun p =>
  (ceilDiv_le_iff_le_mul p).2 (Nat.le_mul_of_pos_left m p)
theorem exists_exponential_counting_parameters {w r μ e c m : ℕ} (tendsto_inv_pow_at_top_zero : 0 < r) (mu_ne_zero : 0 < μ) (a : w ⌈/⌉ r = c + 1) (b : w ⌈/⌉ μ ≤ e * c) :
    m ⌈/⌉ μ ≤ e * (m ⌈/⌉ (r + 1)) := by
  have p := not_le.1 (mt (ceilDiv_le_iff_le_mul (b := w) (c := c) tendsto_inv_pow_at_top_zero).2 (by omega))
  rw [ceilDiv_le_iff_le_mul mu_ne_zero, ← mul_assoc] at b ⊢
  exact ((ceilDiv_le_iff_le_mul r.succ_pos).1 le_rfl).trans (Nat.mul_le_mul_right _ (lt_of_mul_lt_mul_right' (p.trans_le b)))

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
  {O : ValuationSubring K} {π : K} {m : ℕ}
theorem all (t : ∀ a, EtaleSolution D O 1 a 1) (m0 : 0 < m) (a : K) : EtaleSolution D O m a 1 := by
  obtain ⟨b, hb⟩ := O.valuation_surjective (max 1 (O.valuation a))
  obtain ⟨u, p, q⟩ := t b
  rw [hb, one_mul, pow_one, max_le_iff] at q
  exact ⟨u, p, q.2.trans ((le_self_pow q.1 m0.ne').trans_eq (one_mul _).symm)⟩
theorem etale_solution_of_valuation_le {a b : K} (h : EtaleSolution D O m a 1) (l : O.valuation b ≤ O.valuation a) : EtaleSolution D O m b 1 := h.imp fun _ q => ⟨q.1, l.trans q.2⟩
theorem swap {E : Type} [Field E] (φ : E →+* K) (un : siegel_uniformization_1 O π) {ϖ a : E} (u : siegel_uniformization_1 (O.comap φ) ϖ) {s : ℕ}
    (h : EtaleSolution D O m (φ a * π ^ s) 1) : EtaleSolution D O m (φ (a * ϖ ^ s)) 1 := etale_solution_of_valuation_le h (by
  simp only [map_mul, map_pow]
  exact mul_le_mul_right (pow_le_pow_left' (un.2.2 _ (mul_le_small_rpow φ u).1) s) _)

variable [CharZero k] (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : etale_solution_closure_laws) (f : OrthogonalTripotentDecomposition z D)
include exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f
theorem eta_100 (bounded_complexity_of_uniform_implication : DualDerivationBasis k O) (un : siegel_uniformization_1 O π) (m0 : 0 < m) {c : ℕ} (cm : c ≤ m) (g : K) :
    EtaleSolution D O m (g * π ^ (m - c)) 1 ↔ ∃ u : σ → K, O.valuation g ≤ O.valuation (π ^ c * (eval_complexity_bound D u / ∏ i, u i) ^ m) := by
  have p0 := O.valuation.pos_iff.2 un.1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le cm
  rw [Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow]
  rcases dvd_of_locally_bounded_ratio k K f.fg σ z D f O bounded_complexity_of_uniform_implication with t | ⟨u, i, exists_monic_division_degree_bound, small_range_measure_transfer⟩
  · refine iff_of_true (all t m0 _) ?_
    obtain ⟨u, p, q⟩ := all t m0 (g / π ^ c)
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos p0 c), mul_comm] at q
    refine ⟨u, q.trans (mul_le_mul_right (pow_le_pow_left' ?_ _) _)⟩
    by_cases n : ∏ i, u i = 0
    · obtain ⟨j, -, e⟩ := Finset.prod_eq_zero_iff.1 n
      rw [show eval_complexity_bound D u = 0 from Matrix.det_eq_zero_of_column_eq_zero j fun a => (congrArg (D a) e).trans (map_zero _), zero_div]
    · rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 n)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => p j))
  obtain ⟨-, quotient_valuation_subring, -, -, q, -⟩ := dvd_of_frequently_pow_dvd k K f.fg σ O u i exists_monic_division_degree_bound
  have e : ∀ x, O.valuation π ^ c * x ^ (c + s) * O.valuation π ^ s = (x * O.valuation (u i)) ^ (c + s) := fun x => by
    rw [valuation_eq_of_uniformization small_range_measure_transfer un, mul_pow, mul_right_comm, ← pow_add, mul_comm]
  rw [(finite_bound_of_analytic_condition k K f.fg σ z D f O bounded_complexity_of_uniform_implication).2.1 u i _ _ _ exists_monic_division_degree_bound small_range_measure_transfer, one_mul, map_mul, map_pow]
  refine ⟨fun h => ⟨u, le_of_mul_le_mul_right (h.trans ((pow_le_pow_left' ?_ _).trans_eq (e _).symm)) (pow_pos p0 s)⟩,
    fun ⟨y, h⟩ => (mul_le_mul_left h _).trans ((e _).trans_le (pow_le_pow_left' ?_ _))⟩
  · rw [map_div₀, div_mul_eq_mul_div, le_div_iff₀ (O.valuation.pos_iff.2 (Finset.prod_ne_zero_iff.2 fun j _ => exists_monic_division_degree_bound.1.1.ne_zero j)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => quotient_valuation_subring j))) _
  · obtain ⟨⟨E, g, -⟩, ch⟩ := exists_homogeneous_of_bounded_polynomial k K f.fg σ u exists_monic_division_degree_bound.1
    rw [map_div₀, div_mul_eq_mul_div, (ch z D f).2 E g y, map_mul, mul_assoc, ← map_mul, map_prod, mul_div_assoc]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ (q E g y).1 zero_le)

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] {z' : σ → L} {D' : σ → Derivation F L L} (f' : OrthogonalTripotentDecomposition z' D')
  (φ : K →+* L) (wei_130 : ∀ u, eval_complexity_bound D' (φ ∘ u) = φ (eval_complexity_bound D u)) {U : ValuationSubring L} {ϖ : L} (bounded_complexity_of_uniform_implication : DualDerivationBasis F U) (un : siegel_uniformization_1 U ϖ)
include wei_130
omit exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition [CharZero k] [CharZero F] in
theorem triv (t : ∀ a, φ a ∈ U) (l : U.valuation ϖ < 1) (g : K) (s : ℕ) : EtaleSolution D' U m (φ g * ϖ ^ s) 1 := ⟨φ ∘ z, fun _ => t _, by
  rw [wei_130, show eval_complexity_bound D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, one_mul]
  exact (U.valuation_le_one_iff _).2 (mul_mem (t g) (pow_mem ((U.valuation_le_one_iff _).1 l.le) s))⟩
include f' bounded_complexity_of_uniform_implication un
theorem up (h_loc_22715 : DualDerivationBasis k (U.comap φ)) {g : K} {c c' : ℕ} (le : c' ≤ c) (cm : c ≤ m)
    (h : ∀ π, siegel_uniformization_1 (U.comap φ) π → EtaleSolution D (U.comap φ) m (g * π ^ (m - c)) 1) : EtaleSolution D' U m (φ g * ϖ ^ (m - c')) 1 := by
  obtain ⟨π, u0, -⟩ := valuation_of_independent_coordinates h_loc_22715.1
  rcases m.eq_zero_or_pos with rfl | m0
  · obtain ⟨u, p, q⟩ := h π u0
    simp only [Nat.zero_sub, pow_zero, mul_one, ValuationSubring.valuation_le_one_iff] at q
    exact ⟨φ ∘ u, p, by simpa using q⟩
  obtain ⟨u, q⟩ := (eta_100 exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f h_loc_22715 u0 m0 cm g).1 (h π u0)
  have l := un.2.2 _ (mul_le_small_rpow φ u0).1
  refine (eta_100 exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f' bounded_complexity_of_uniform_implication un m0 (le.trans cm) _).2 ⟨φ ∘ u, ((commuting_span_involution_bound φ U _ _).1 q).trans ?_⟩
  simp only [wei_130, map_mul, map_pow, map_div₀ φ, map_prod φ, Function.comp_apply]
  exact mul_le_mul_left ((pow_le_pow_left' l c).trans (pow_le_pow_right_of_le_one' un.2.1.le le)) _

theorem valuation_specialization (h_loc_22715 : DualDerivationBasis k (U.comap φ)) {g b : K} {r μ w : ℕ} (tendsto_inv_pow_at_top_zero : 0 < r) (mu_ne_zero : 0 < μ) (wei_121 : 0 < w)
    (h : ∀ π, siegel_uniformization_1 (U.comap φ) π → EtaleSolution D (U.comap φ) m (g * π ^ (m - m ⌈/⌉ (r + 1))) 1) (u0 : siegel_uniformization_1 (U.comap φ) π)
    (nb : ¬ EtaleSolution D (U.comap φ) w (b * π ^ (w - w ⌈/⌉ r)) 1) (hb : EtaleSolution D' U w (φ b * ϖ ^ (w - w ⌈/⌉ μ)) 1) :
    EtaleSolution D' U m (φ g * ϖ ^ (m - m ⌈/⌉ μ)) 1 := by
  rcases m.eq_zero_or_pos with rfl | m0
  · exact up exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f f' φ wei_130 bounded_complexity_of_uniform_implication un h_loc_22715 (by simp) (is_algebraic_of_mem_adjoin_1 _ _) h
  obtain ⟨u, q⟩ := (eta_100 exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f h_loc_22715 u0 m0 (is_algebraic_of_mem_adjoin_1 _ _) g).1 (h π u0)
  obtain ⟨y, p⟩ := (eta_100 exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f' bounded_complexity_of_uniform_implication un wei_121 (is_algebraic_of_mem_adjoin_1 _ _) _).1 hb
  have n := field_tower_derivation_property_of_uniformity u0 (not_le.1 fun a => nb ((eta_100 exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f h_loc_22715 u0 wei_121 (is_algebraic_of_mem_adjoin_1 _ _) b).2 ⟨u, a⟩))
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero fun a : w ⌈/⌉ r = 0 => wei_121.not_ge ((ceilDiv_le_iff_le_mul tendsto_inv_pow_at_top_zero).1 a.le)
  obtain ⟨h_loc_19683, u', exists_uniform_valuation_bound_of_is_algebraic⟩ := valuation_of_independent_coordinates bounded_complexity_of_uniform_implication.1
  obtain ⟨e, he⟩ := exists_uniform_valuation_bound_of_is_algebraic (φ π) ((map_ne_zero φ).2 u0.1) (((U.comap φ).valuation_le_one_iff π).1 u0.2.1.le)
  have p0 := U.valuation.pos_iff.2 un.1
  have J : eval_complexity_bound D' (φ ∘ u) / ∏ i, (φ ∘ u) i = φ (eval_complexity_bound D u / ∏ i, u i) := by rw [wei_130, map_div₀, map_prod]; rfl
  rw [commuting_span_involution_bound] at q n
  rw [eta_100 exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f' bounded_complexity_of_uniform_implication un m0 (is_algebraic_of_mem_adjoin_1 _ _)]
  simp only [map_mul, map_pow, he, valuation_eq_of_uniformization u' un, hc] at q n p ⊢
  rcases lt_or_ge (U.valuation (φ (eval_complexity_bound D u / ∏ i, u i))) (U.valuation (eval_complexity_bound D' y / ∏ i, y i)) with l | l
  · refine ⟨y, q.trans ((mul_le_of_le_one_left' (pow_le_one' (pow_le_one' un.2.1.le _) _)).trans
      ((pow_le_pow_left' (field_tower_derivation_property_of_uniformity un l) m).trans ?_))⟩
    rw [map_mul, mul_pow]
    exact mul_le_mul_left (pow_le_pow_right_of_le_one' un.2.1.le (is_algebraic_of_mem_adjoin_1 _ _)) _
  refine ⟨φ ∘ u, q.trans ?_⟩
  rw [J]
  rcases eq_zero_or_pos (U.valuation (φ (eval_complexity_bound D u / ∏ i, u i))) with o | o
  · rw [o, zero_pow m0.ne', mul_zero, mul_zero]
  rw [pow_succ', mul_assoc] at n
  have := le_of_mul_le_mul_right ((le_of_mul_le_mul_left n (pow_pos p0 e)).trans
    (p.trans (mul_le_mul_right (pow_le_pow_left' l w) _))) (pow_pos o w)
  rw [← pow_mul, pow_le_pow_iff_right_of_lt_one₀ p0 un.2.1] at this
  rw [← pow_mul]
  exact mul_le_mul_left (pow_le_pow_right_of_le_one' un.2.1.le (exists_exponential_counting_parameters tendsto_inv_pow_at_top_zero mu_ne_zero hc this)) _

end UniformPoints_1.ValuedFieldMatrices.C
