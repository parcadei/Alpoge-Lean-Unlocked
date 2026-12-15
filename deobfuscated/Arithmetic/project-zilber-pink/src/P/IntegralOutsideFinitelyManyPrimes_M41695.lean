import Mathlib
import P.InvariantSiegelFamily_M82902

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations
open MvPolynomial finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

theorem valuation_nat_eq_one_of_not_dvd_7 (p N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (N : ℂ) = 1 := by
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : ℂ) * p + b * N = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  refine le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V N)) (not_lt.1 fun hlt => ?_)
  have h1 : V.valuation ((a : ℂ) * p) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hV
  have h2 : V.valuation ((b : ℂ) * N) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hlt
  have h3 := Valuation.map_add_lt _ h1 h2
  rw [hab', map_one] at h3
  exact lt_irrefl _ h3

theorem integral_away_from_denominator (β : ℂ) (hβ : β ∈ algebraicClosure ℚ ℂ) : ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → β ∈ V := by
  have h1 : IsAlgebraic ℚ β := mem_algebraicClosure_iff.1 hβ
  have h2 : IsAlgebraic ℤ β := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1
  obtain ⟨y, hy0, hy⟩ := h2.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp h_loc_6042 V hV => ?_⟩
  have hy' : IsIntegral ℤ ((y : ℂ) * β) := by rwa [Algebra.smul_def, eq_intCast] at hy
  have hyV : (y : ℂ) * β ∈ V := by
    have hi : IsIntegral V ((y : ℂ) * β) := hy'.tower_top
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    rw [← hb]; exact b.2
  have com_102 : V.valuation (y : ℂ) = 1 := by
    have h := valuation_nat_eq_one_of_not_dvd_7 p y.natAbs hp h_loc_6042 V hV
    rcases Int.natAbs_eq y with e | e
    · rw [e, Int.cast_natCast]; exact h
    · rw [e, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  rw [← V.valuation_le_one_iff]
  have h3 : V.valuation ((y : ℂ) * β) ≤ 1 := (V.valuation_le_one_iff _).2 hyV
  rwa [map_mul, com_102, one_mul] at h3

theorem integral_outside_finitely_many_primes {ι : Type} [Fintype ι] (β : ι → ℂ) (hβ : ∀ i, β i ∈ algebraicClosure ℚ ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 →
      ∀ i, β i ∈ V := by
  choose N hN h using fun i => integral_away_from_denominator (β i) (hβ i)
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp h_loc_6042 V hV i =>
    h i p hp (fun hd => h_loc_6042 (dvd_trans hd (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem valuation_eq_one_of_inv_mem (V : ValuationSubring ℂ) (β : ℂ) (h0 : β ≠ 0) (h1 : β ∈ V) (h2 : β⁻¹ ∈ V) :
    V.valuation β = 1 := by
  have hle : V.valuation β ≤ 1 := (V.valuation_le_one_iff β).2 h1
  have hle' : V.valuation β⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 h2
  have hm : V.valuation β * V.valuation β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h3 : V.valuation β * V.valuation β⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hle') hlt
  exact absurd hm (ne_of_lt h3)

variable {T : CompatibleLevelOperators}

theorem ideal_tuple_condition_mul {a b : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition a f) (hg : T.ideal_tuple_condition b g) : T.ideal_tuple_condition (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem ideal_tuple_add_1 {a : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition a f) (hg : T.ideal_tuple_condition a g) : T.ideal_tuple_condition a (f + g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ a * T.ev x g := hg s x
  show T.ev (s • x) (f + g) = s.1 ^ a * T.ev x (f + g)
  rw [map_add, map_add, h1, h2]; ring

theorem ideal_tuple_zero_2 (a : ℕ) : T.ideal_tuple_condition a (0 : T.R) := by
  intro s x
  show T.ev (s • x) 0 = s.1 ^ a * T.ev x 0
  simp

theorem ideal_tuple_algebra_map (c : Alg_100) : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R c) := by
  intro s x
  show T.ev (s • x) (algebraMap Alg_100 T.R c) = s.1 ^ 0 * T.ev x (algebraMap Alg_100 T.R c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem ideal_tuple_one : T.ideal_tuple_condition 0 (1 : T.R) := by
  intro s x
  show T.ev (s • x) 1 = s.1 ^ 0 * T.ev x 1
  simp

theorem ideal_tuple_pow_1 {a : ℕ} {f : T.R} (hf : T.ideal_tuple_condition a f) (n : ℕ) : T.ideal_tuple_condition (a * n) (f ^ n) := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero]; exact ideal_tuple_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ideal_tuple_condition_mul ih hf

theorem ideal_tuple_sum {ι : Type} (s : Finset ι) (F : ι → T.R) (a : ℕ) (h : ∀ i ∈ s, T.ideal_tuple_condition a (F i)) :
    T.ideal_tuple_condition a (∑ i ∈ s, F i) :=
  Finset.sum_induction F (T.ideal_tuple_condition a) (fun _ _ => ideal_tuple_add_1) (ideal_tuple_zero_2 a) h

theorem ideal_tuple_monomial_1 (m : T.PadicComplexRealization) (s : Finset m.κ) (e : m.κ → ℕ) :
    T.ideal_tuple_condition (∑ i ∈ s, e i) (∏ i ∈ s, m.z i ^ e i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty]; exact ideal_tuple_one
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := ideal_tuple_pow_1 (m.map_zeta_ratio_inv_action i) (e i)
    rw [one_mul] at h
    exact ideal_tuple_condition_mul h ih

theorem ideal_tuple_monomial (m : T.PadicComplexRealization) (μ : m.κ →₀ ℕ) : T.ideal_tuple_condition μ.degree (μ.prod fun i k => m.z i ^ k) := by
  rw [Finsupp.degree_apply]
  exact ideal_tuple_monomial_1 m μ.support μ

theorem ideal_tuple_homogeneous_component (m : T.PadicComplexRealization) (P : MvPolynomial m.κ Alg_100) (n : ℕ) :
    T.ideal_tuple_condition n (aeval m.z (homogeneousComponent n P)) := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine ideal_tuple_sum _ _ n fun μ hμ => ?_
  rw [aeval_monomial]
  have hd : μ.degree = n := (Finset.mem_filter.1 hμ).2
  have h := ideal_tuple_condition_mul (ideal_tuple_algebra_map (T := T) (P.coeff μ)) (ideal_tuple_monomial m μ)
  rwa [zero_add, hd] at h

theorem eq_zero_of_all_evaluations_zero (T : CompatibleLevelOperators) (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn Alg_100 id ({f} : Set T.R) := (linearIndepOn_singleton_iff Alg_100).2 hf
  have h2 := (T.ind _ h1).ne_zero (Set.mem_singleton f)
  exact h2 (funext h)

theorem aeval_eq_aeval_homogeneous_component (m : T.PadicComplexRealization) (d : ℕ) (P : MvPolynomial m.κ Alg_100) (h : T.ideal_tuple_condition d (aeval m.z P)) :
    aeval m.z P = aeval m.z (homogeneousComponent d P) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_all_evaluations_zero T
  intro x
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ j, c j = T.ev x (aeval m.z (homogeneousComponent j P)) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∀ y, T.ev y (aeval m.z P) = ∑ j ∈ Finset.range (P.totalDegree + 1),
      T.ev y (aeval m.z (homogeneousComponent j P)) := by
    intro y
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum]
  have exists_mvpolynomial_of_bivariate : (∑ j ∈ Finset.range (P.totalDegree + 1), Polynomial.C (c j) * Polynomial.X ^ j) =
      Polynomial.C (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * Polynomial.X ^ d := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    have hs0 : s ≠ 0 := hs
    have e1 : T.ev (Units.mk0 s hs0 • x) (aeval m.z P) = s ^ d * T.ev x (aeval m.z P) :=
      h (Units.mk0 s hs0) x
    have e2 : ∀ j, T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) = s ^ j * c j := by
      intro j; rw [hc j]; exact ideal_tuple_homogeneous_component m P j (Units.mk0 s hs0) x
    have key : ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j =
        (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
      calc ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j
          = ∑ j ∈ Finset.range (P.totalDegree + 1),
              T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [e2 j]; ring
        _ = T.ev (Units.mk0 s hs0 • x) (aeval m.z P) := (hsum _).symm
        _ = s ^ d * T.ev x (aeval m.z P) := e1
        _ = (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
            rw [hsum x, mul_comm]
            exact congrArg (· * s ^ d) (Finset.sum_congr rfl fun j _ => (hc j).symm)
    show Polynomial.eval s _ = Polynomial.eval s _
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using key
  have h_loc_16179 : ∀ j ∈ Finset.range (P.totalDegree + 1), j ≠ d → c j = 0 := by
    intro j hj h_loc_2026
    have h2 := congrArg (fun p => Polynomial.coeff p j) exists_mvpolynomial_of_bivariate
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h2
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h' => absurd hj h'), if_pos rfl,
      if_neg h_loc_2026] at h2
    exact h2
  rw [map_sub, hsum x, Finset.sum_eq_single d, sub_self]
  · intro b hb noe_100; rw [← hc b]; exact h_loc_16179 b hb noe_100
  · intro hd'
    rw [homogeneousComponent_eq_zero, map_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at hd'
    omega

def differential_generators_up_to_degree (m : T.PadicComplexRealization) (d : ℕ) : Finset T.R := by
  classical exact (Finset.finsuppAntidiag Finset.univ d).image fun μ => μ.prod fun i k => m.z i ^ k

def differential_degree_submodule (m : T.PadicComplexRealization) (d : ℕ) : Submodule Alg_100 T.R := Submodule.span Alg_100 (differential_generators_up_to_degree m d : Set T.R)

instance finite_dimensional_differential_span (m : T.PadicComplexRealization) (d : ℕ) : FiniteDimensional Alg_100 (differential_degree_submodule m d) := by
  unfold differential_degree_submodule; infer_instance

theorem homogeneous_eval_mem_graded_piece (m : T.PadicComplexRealization) (d : ℕ) (P : MvPolynomial m.κ Alg_100) :
    aeval m.z (homogeneousComponent d P) ∈ differential_degree_submodule m d := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hd : μ.degree = d := (Finset.mem_filter.1 hμ).2
  unfold differential_generators_up_to_degree
  rw [Finset.coe_image]
  exact Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2
    ⟨(Finsupp.degree_eq_sum μ).symm.trans hd, Finset.subset_univ _⟩))

theorem mem_adjoin_and_ideal_tuple (m : T.PadicComplexRealization) (d : ℕ) (f : T.R) (hf : f ∈ differential_degree_submodule m d) :
    f ∈ Algebra.adjoin Alg_100 (Set.range m.z) ∧ T.ideal_tuple_condition d f := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    simp only [differential_generators_up_to_degree, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_finsuppAntidiag] at hx
    obtain ⟨μ, ⟨hμ, -⟩, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ _
      exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
    · have exists_weighted_homogeneous_monic_relation : μ.degree = d := (Finsupp.degree_eq_sum μ).trans hμ
      rw [← exists_weighted_homogeneous_monic_relation]; exact ideal_tuple_monomial m μ
  | zero => exact ⟨Subalgebra.zero_mem _, ideal_tuple_zero_2 d⟩
  | add x y _ _ hx hy => exact ⟨Subalgebra.add_mem _ hx.1 hy.1, ideal_tuple_add_1 hx.2 hy.2⟩
  | smul c x _ hx =>
    refine ⟨Subalgebra.smul_mem _ hx.1 c, ?_⟩
    rw [Algebra.smul_def]
    have h := ideal_tuple_condition_mul (ideal_tuple_algebra_map (T := T) c) hx.2
    rwa [zero_add] at h

theorem mem_adjoin_of_mem_algebra (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (f : T.R)
    (hf : f ∈ m.A V K) : f ∈ Algebra.adjoin Alg_100 (Set.range m.z) := by
  have hle : m.A V K ≤ (Algebra.adjoin Alg_100 (Set.range m.z)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨i, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hy
      exact Subalgebra.algebraMap_mem _ b
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact hle hf

theorem exists_algebraic_evaluation (m : T.PadicComplexRealization) (x : T.X) (hx : m.cartier_image_condition Alg_100 x) (f : T.R)
    (hf : f ∈ Algebra.adjoin Alg_100 (Set.range m.z)) : ∃ c : Alg_100, (c : ℂ) = T.ev x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨⟨_, hx i⟩, rfl⟩
  | algebraMap r => exact ⟨r, by rw [AlgHom.commutes]; rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 + c2, by rw [map_add, ← h1, ← h2]; rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 * c2, by rw [map_mul, ← h1, ← h2]; rfl⟩

theorem eval_mem_algebraic_numbers (m : T.PadicComplexRealization) (x : T.X) (hx : m.cartier_image_condition Alg_100 x) (f : T.R)
    (hf : f ∈ Algebra.adjoin Alg_100 (Set.range m.z)) : T.ev x f ∈ Alg_100 := by
  obtain ⟨c, hc⟩ := exists_algebraic_evaluation m x hx f hf
  rw [← hc]; exact c.2

theorem mem_graded_piece_of_ideal_tuple (m : T.PadicComplexRealization) (d : ℕ) (f : T.R) (hf : f ∈ Algebra.adjoin Alg_100 (Set.range m.z))
    (hd : T.ideal_tuple_condition d f) : f ∈ differential_degree_submodule m d := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hf
  rw [aeval_eq_aeval_homogeneous_component m d P hd]
  exact homogeneous_eval_mem_graded_piece m d P

theorem generator_mem_top_algebra (m : T.PadicComplexRealization) (d : ℕ) (V : ValuationSubring ℂ) (g : T.R) (hg : g ∈ differential_generators_up_to_degree m d) :
    g ∈ m.A V ⊤ := by
  classical
  unfold differential_generators_up_to_degree at hg
  obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hg
  show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ m.A V ⊤
  exact prod_mem fun i _ => pow_mem (show m.z i ∈ m.A V ⊤ from
    Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))) _

theorem linear_combination_mem_chart (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (G : Finset T.R) (hG : ∀ g ∈ G, g ∈ m.A V ⊤)
    (c : T.R → Alg_100) (hc : ∀ g ∈ G, V.valuation (c g : ℂ) < 1) (a : m.A V ⊤)
    (ha : a.1 = ∑ g ∈ G, c g • g) : a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := by
  have hk : ∀ g ∈ G, algebraMap Alg_100 T.R (c g) ∈ m.A V ⊤ := fun g hg =>
    Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨c g, Subring.mem_comap.2 (Subring.mem_inf.2
      ⟨(V.valuation_le_one_iff _).1 (le_of_lt (hc g hg)), by simp⟩), rfl⟩))
  have e : a = ∑ g ∈ G.attach, (⟨algebraMap Alg_100 T.R (c g), hk g.1 g.2⟩ : m.A V ⊤) * ⟨g.1, hG g.1 g.2⟩ := by
    apply Subtype.ext
    rw [ha, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach G (fun g => c g • g)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [e]
  exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c g.1, hc g.1 g.2, rfl⟩)

def graded_evaluation_map (m : T.PadicComplexRealization) (d : ℕ) (y : T.X) : differential_degree_submodule m d →ₗ[Alg_100] ℂ :=
  (T.ev y).toLinearMap ∘ₗ (differential_degree_submodule m d).subtype

def finite_evaluation_span (m : T.PadicComplexRealization) (d : ℕ) (F : Finset T.X) : Submodule Alg_100 (differential_degree_submodule m d) :=
  ⨅ y : F, LinearMap.ker (graded_evaluation_map m d y.1)

theorem exists_finite_separating_evaluations (m : T.PadicComplexRealization) (d : ℕ) (S : Set T.X)
    (hinj : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) :
    ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ finite_evaluation_span m d F = ⊥ := by
  classical
  obtain ⟨K0, ⟨F, h_mem_2241, rfl⟩, stable_subspace_of_commuting_span⟩ := IsArtinian.set_has_minimal
    {K | ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ finite_evaluation_span m d F = K} ⟨_, ∅, by simp, rfl⟩
  refine ⟨F, h_mem_2241, (Submodule.eq_bot_iff _).2 fun u hu => ?_⟩
  have szp_100 : ∀ x ∈ S, T.ev x u.1 = 0 := by
    intro x hx
    have hle : finite_evaluation_span m d (insert x F) ≤ finite_evaluation_span m d F :=
      le_iInf fun y => iInf_le_of_le ⟨y.1, Finset.mem_insert_of_mem y.2⟩ le_rfl
    have heq : finite_evaluation_span m d (insert x F) = finite_evaluation_span m d F := by
      by_contra eva_108
      exact stable_subspace_of_commuting_span _ ⟨insert x F, by rw [Finset.coe_insert]; exact Set.insert_subset hx h_mem_2241, rfl⟩
        (lt_of_le_of_ne hle eva_108)
    have hu' : u ∈ finite_evaluation_span m d (insert x F) := heq ▸ hu
    have h2 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hu' ⟨x, Finset.mem_insert_self x F⟩)
    exact h2
  have h_loc_11555 := mem_adjoin_and_ideal_tuple m d u.1 u.2
  exact (Submodule.coe_eq_zero).1 (hinj u.1 ((m.full u.1).2 h_loc_11555.1) h_loc_11555.2 szp_100)

theorem matrix_image_mem_adjoin (m : T.PadicComplexRealization) (c : m.κ →₀ ℕ) : m.compare_compatible_matrix_images c ∈ Algebra.adjoin Alg_100 (Set.range m.z) := by
  show (∏ i ∈ c.support, m.z i ^ c i) ∈ _
  exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

theorem field_valuation_bound_holds : field_valuation_bound := by
  classical
  intro T m d S hS hinj
  obtain ⟨F, h_mem_2241, hK⟩ := exists_finite_separating_evaluations m d S hinj
  set E : differential_degree_submodule m d →ₗ[Alg_100] (F → ℂ) := LinearMap.pi fun y : F => graded_evaluation_map m d y.1 with hE
  have exists_det_difference_representation : LinearMap.ker E = ⊥ := by rw [hE, LinearMap.ker_pi]; exact hK
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective E exists_det_difference_representation
  have hlo_136 : ∀ j : F, ∃ c : T.R → Alg_100, ∑ g ∈ differential_generators_up_to_degree m d, c g • g = ((L (Pi.single j 1) : differential_degree_submodule m d) : T.R) := by
    intro j
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (L (Pi.single j 1)).2
    exact ⟨c, hc⟩
  choose cf hcf using hlo_136
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : F, ∃ c ∈ m.χ, ∀ i ∈ c.support, T.ev x.1 (m.z i) ≠ 0 := fun x =>
    ((m.homogeneous_system_of_integral_extension fun i => T.ev x.1 (m.z i)).1 ⟨x.1, rfl⟩).1
  choose complex_of_rooted_direction_system h_arg_9631 h_arg_414 using exists_ad_nilpotent_eigenvector_of_row_pairings
  have eva_108 : ∀ x : F, T.ev x.1 (m.compare_compatible_matrix_images (complex_of_rooted_direction_system x)) ≠ 0 := by
    intro x
    show T.ev x.1 (∏ i ∈ (complex_of_rooted_direction_system x).support, m.z i ^ (complex_of_rooted_direction_system x) i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_arg_414 x i hi)
  have hQ : ∀ x : F, T.ev x.1 (m.compare_compatible_matrix_images (complex_of_rooted_direction_system x)) ∈ Alg_100 := fun x =>
    eval_mem_algebraic_numbers m x.1 (hS x.1 (h_mem_2241 x.2)) _ (matrix_image_mem_adjoin m (complex_of_rooted_direction_system x))
  obtain ⟨exists_symplectic_action_with_shift, hN1, h1⟩ := integral_outside_finitely_many_primes (fun q : F × m.κ => T.ev q.1.1 (m.z q.2)) (fun q => hS q.1.1 (h_mem_2241 q.1.2) q.2)
  obtain ⟨N2, hN2, h2⟩ := integral_outside_finitely_many_primes (fun x : F => T.ev x.1 (m.compare_compatible_matrix_images (complex_of_rooted_direction_system x))) hQ
  obtain ⟨integral_block_form, size_le_theta_pow, h3⟩ := integral_outside_finitely_many_primes (fun x : F => (T.ev x.1 (m.compare_compatible_matrix_images (complex_of_rooted_direction_system x)))⁻¹) (fun x => inv_mem (hQ x))
  obtain ⟨dedekind_model_condition_3, polynomial_relations, h4⟩ := integral_outside_finitely_many_primes (fun q : F × differential_generators_up_to_degree m d => ((cf q.1 q.2.1 : Alg_100) : ℂ)) (fun q => (cf q.1 q.2.1).2)
  refine ⟨↑F, h_mem_2241, F.finite_toSet, exists_symplectic_action_with_shift * N2 * integral_block_form * dedekind_model_condition_3, by positivity, fun p hp h_loc_6042 V hV => ?_⟩
  have d1 : ¬ p ∣ exists_symplectic_action_with_shift := fun h => h_loc_6042 (((h.mul_right N2).mul_right integral_block_form).mul_right dedekind_model_condition_3)
  have d2 : ¬ p ∣ N2 := fun h => h_loc_6042 (((h.mul_left exists_symplectic_action_with_shift).mul_right integral_block_form).mul_right dedekind_model_condition_3)
  have d3 : ¬ p ∣ integral_block_form := fun h => h_loc_6042 ((h.mul_left (exists_symplectic_action_with_shift * N2)).mul_right dedekind_model_condition_3)
  have analytic_complexity_bound : ¬ p ∣ dedekind_model_condition_3 := fun h => h_loc_6042 (h.mul_left (exists_symplectic_action_with_shift * N2 * integral_block_form))
  have g1 := h1 p hp d1 V hV
  have g2 := h2 p hp d2 V hV
  have lift_compatibility_of_intertwining := h3 p hp d3 V hV
  have level_subgroup_of_matrix_and_polynomial := h4 p hp analytic_complexity_bound V hV
  refine ⟨?_, ?_⟩
  · intro a ha h_loc_18716
    have hadj := mem_adjoin_of_mem_algebra m V ⊤ a.1 a.2
    have haU : a.1 ∈ differential_degree_submodule m d := mem_graded_piece_of_ideal_tuple m d a.1 hadj ha
    have hq : ∀ y : F, ∃ q : Alg_100, (q : ℂ) = T.ev y.1 a.1 := fun y => exists_algebraic_evaluation m y.1 (hS y.1 (h_mem_2241 y.2)) a.1 hadj
    choose q hq using hq
    have h_loc_22855 : E ⟨a.1, haU⟩ = ∑ j : F, q j • Pi.single j (1 : ℂ) := by
      funext k
      have hk : E ⟨a.1, haU⟩ k = T.ev k.1 a.1 := rfl
      rw [hk, ← hq k, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, mul_one]; rfl
      · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hu : (⟨a.1, haU⟩ : differential_degree_submodule m d) = ∑ j : F, q j • L (Pi.single j 1) := by
      have h := LinearMap.congr_fun hL ⟨a.1, haU⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [← h, h_loc_22855, map_sum]
      simp only [map_smul]
    have ha' : a.1 = ∑ g ∈ differential_generators_up_to_degree m d, (∑ j : F, q j * cf j g) • g := by
      calc a.1 = ((⟨a.1, haU⟩ : differential_degree_submodule m d) : T.R) := rfl
        _ = ∑ j : F, q j • ((L (Pi.single j 1) : differential_degree_submodule m d) : T.R) := by
          rw [hu, Submodule.coe_sum]; simp only [Submodule.coe_smul]
        _ = ∑ j : F, q j • ∑ g ∈ differential_generators_up_to_degree m d, cf j g • g := by simp only [← hcf]
        _ = ∑ g ∈ differential_generators_up_to_degree m d, (∑ j : F, q j * cf j g) • g := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    refine linear_combination_mem_chart m V (differential_generators_up_to_degree m d) (generator_mem_top_algebra m d V) (fun g => ∑ j : F, q j * cf j g) ?_ a ha'
    intro g hg
    push_cast
    refine (V.valuation).map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    have h_ne_zero_254 : V.valuation (q j : ℂ) < 1 := by rw [hq j]; exact h_loc_18716 j.1 j.2
    have hcj : V.valuation (cf j g : ℂ) ≤ 1 := (V.valuation_le_one_iff _).2 (level_subgroup_of_matrix_and_polynomial (j, ⟨g, hg⟩))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hcj) h_ne_zero_254
  · intro x hx
    exact ⟨fun i => g1 (⟨x, hx⟩, i), complex_of_rooted_direction_system ⟨x, hx⟩, h_arg_9631 ⟨x, hx⟩,
      valuation_eq_one_of_inv_mem V _ (eva_108 ⟨x, hx⟩) (g2 ⟨x, hx⟩) (lift_compatibility_of_intertwining ⟨x, hx⟩)⟩

end finite_scale_index.IntegralValuations
