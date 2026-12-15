import P.CommonFormallyEtaleHypersurfaceChart_M47699
import P.MemIffSupportWeightLe_M28137

section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def witt_evaluation_submodule {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (weight_filtration_1 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def bounded_adjoin_representation {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def polynomial_elimination_condition_70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (witt_evaluation_submodule p K n x) ∧ (1 : S) ∈ witt_evaluation_submodule p K n x 0 ∧
    (∀ a b y z, y ∈ witt_evaluation_submodule p K n x a → z ∈ witt_evaluation_submodule p K n x b → y * z ∈ witt_evaluation_submodule p K n x (a + b)) ∧
    (∀ l, bounded_adjoin_representation p K n x 1 (x l)) ∧ (∀ m : ℤ, bounded_adjoin_representation p K n x 0 m) ∧
    (∀ (c : ℕ) a b, bounded_adjoin_representation p K n x c a → bounded_adjoin_representation p K n x c b → bounded_adjoin_representation p K n x c (a + b) ∧
        bounded_adjoin_representation p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, bounded_adjoin_representation p K n x c a → bounded_adjoin_representation p K n x c' b →
        bounded_adjoin_representation p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, bounded_adjoin_representation p K n x c (y l)) →
      witt_evaluation_submodule p K n y k ≤ witt_evaluation_submodule p K n x (c * k)

def polynomial_parametrization_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ witt_evaluation_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ witt_evaluation_submodule p K n x ((c + 1) * k : ℕ)

def sum_mem_witt_submodule_of_const_base_change : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ witt_evaluation_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ witt_evaluation_submodule p K n x k

def weighted_norm_mul_le {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def weighted_norm_specialization_condition : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j =
        (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1),
          (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def witt_splitting_of_separable_reduction : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i =>
        (Θ i).coeff 0

def FieldTuple : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (p : ℕ)
    [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (k : ℝ),
      0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] (x : WittCoordinateLift p (σ ⊕ ν) Ω)
        (β : WittVector p Ω)
      (Z : WittCoordinateLift p ζ Ω), let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)
      Function.Injective (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x) →
          (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, eval_nested_mv_polynomial c' x 𝒜.D * Z i = eval_polynomial_mv_polynomial c' x 0 (𝒜.z f i)) → eval_nested_mv_polynomial c' x 𝒜.D * β =
          eval_polynomial_mv_polynomial c' x 0 (𝒜.β f) →
      ∃ y ∈ witt_evaluation_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n Z k,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k, 𝒜.CommonFormallyEtaleHypersurfaceChart p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure TrivialPolynomialReduction {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : SeparatingFormFamily γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (eval_nested_mv_polynomial c x ℬ.D) →
    let χ := eval_nested_mv_polynomial c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, eval_nested_mv_polynomial c x ℬ.D * β = eval_polynomial_mv_polynomial c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, eval_nested_mv_polynomial c x ℬ.D * Z w = eval_polynomial_mv_polynomial c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
            (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
            (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := eval_nested_mv_polynomial c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 =
          𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      eval_nested_mv_polynomial c x ℬ.D ≠ 0

def integer_mv_polynomial_size_bound {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, weighted_norm_mul_le ε i ^ E

end w_arith.V.SeparatingFormFamily

end

end

section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem relation_weight_single_1 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : RelationTerm dep) (e : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) (Finsupp.single w e) = e * exists_monic_division_degree_bound p w := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem ev_monomial_single_add (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S]
    [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : RelationTerm dep) (e : ℕ) (a : Mat_100 dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) =
        (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) =
      monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]

theorem eval_teichmuller_option (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type}
    [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : Mat_100 fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : Mat_100 fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        finrank_adjoin_le_card_of_galois_labels p 1 a = m * ((p : ℝ) / p ^ n) + finrank_adjoin_le_card_of_galois_labels p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [finrank_adjoin_le_card_of_galois_labels]⟩
  next w e a _ he ih =>
    rw [ev_monomial_single_add, support_partial_degree_add, relation_weight_single_1]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * exists_monic_division_degree_bound (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + finrank_adjoin_le_card_of_galois_labels p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + finrank_adjoin_le_card_of_galois_labels p 1 b
          rw [hd]
          simp only [exists_monic_division_degree_bound, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (RelationTerm fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t)
              (ev_monomial_single_add p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [support_partial_degree_add, relation_weight_single_1, hd]
        simp only [exists_monic_division_degree_bound, id]
        ring

theorem polynomial_parametrization_condition_holds : polynomial_parametrization_condition_1 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu wed_100 y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, h_mem_1051⟩ := Submodule.mem_map.1 (wed_100 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at h_mem_1051
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have h_loc_21562 : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := (mem_iff_support_weight_le.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases eval_teichmuller_option p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 b := degree_nonneg_of_effective (fun _ => zero_le_one) b
  have parabolic_lie_automorphism_iff_real : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [h_loc_21562]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have h_monic_17 : monomial b (1 : K) ∈ weight_filtration_1 p (fun _ : η => n) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 b) :=
      mem_iff_support_weight_le.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1,
      mem_iff_support_weight_le.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, h_mem_1051]⟩
  refine (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hP (k * p ^ (n - 1) - m)) h_monic_17) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← h_loc_21562]
    ring
  have spe_100 : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, spe_100]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) parabolic_lie_automorphism_iff_real]

end w_arith.V.SeparatingFormFamily

end

end

section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

namespace uniform_ideal_estimate

theorem weighted_eval_mem_filtration {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have ten_101 : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have h_monic_17 : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add,
            Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (ten_101 v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (h_monic_17 m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem witt_evaluation_submodule_mono : Monotone (witt_evaluation_submodule p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, mem_iff_support_weight_le.2 fun m hm => (mem_iff_support_weight_le.1 hQ m hm).trans hab, rfl⟩

theorem mul_mem_witt_evaluation_submodule {a b : ℝ} {y z : S} (hy : y ∈ witt_evaluation_submodule p K n x a)
    (hz : z ∈ witt_evaluation_submodule p K n x b) :
    y * z ∈ witt_evaluation_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mul_mem_weight_filtration_add_2 hQ hR, by simp⟩

theorem one_mem_witt_evaluation_zero : (1 : S) ∈ witt_evaluation_submodule p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, mem_iff_support_weight_le.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [finrank_adjoin_le_card_of_galois_labels]
  · exact absurd rfl hm

theorem int_mul_mem_witt_evaluation (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ witt_evaluation_submodule p K n x γ) :
    (m : S) * y ∈ witt_evaluation_submodule p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem witt_matrix_lift_bound (v : RelationTerm fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ witt_evaluation_submodule p K n x (exists_monic_division_degree_bound p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, mem_iff_support_weight_le.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

theorem aeval_esymm_mem_witt_submodule {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ witt_evaluation_submodule p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with h_le_3292 | h_le_3292
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact h_le_3292)]
    simp
  · have height_bound_prod : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [height_bound_prod, hcard, Nat.sub_sub_self h_le_3292] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have qua_113 : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [qua_113]
    have wed_100 : (x l).coeff 0 ∈ witt_evaluation_submodule p K n x ((p : ℝ) / p ^ n) := by
      simpa [exists_monic_division_degree_bound] using witt_matrix_lift_bound (K := K) x (⟨(l, 0), hn⟩ : RelationTerm fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using wed_100
    · simpa using neg_mem wed_100

theorem sum_pow_mem_witt_evaluation_submodule {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ witt_evaluation_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      witt_evaluation_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := int_mul_mem_witt_evaluation x (N : ℤ) (one_mem_witt_evaluation_zero (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := int_mul_mem_witt_evaluation x ((-1) ^ (a + 1) * a)
            (aeval_esymm_mem_witt_submodule (K := K) x e hn he ha)
        push_cast at h
        refine witt_evaluation_submodule_mono (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, nor_101⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have h_le_6513 : 0 < c.1 ∧ c.1 < a := by simpa using nor_101
        have h := int_mul_mem_witt_evaluation x ((-1) ^ c.1)
          (mul_mem_witt_evaluation_submodule x (aeval_esymm_mem_witt_submodule (K := K) x e hn he h_le_6513.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine witt_evaluation_submodule_mono (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def bounded_coordinate_submodule_1 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ witt_evaluation_submodule p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem bounded_coordinate_submodule_mono {N : ℕ} (e : Fin N → S) : Monotone (bounded_coordinate_submodule_1 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, witt_evaluation_submodule_mono x (by linarith) hs, rfl⟩

theorem one_mem_bounded_coordinate_submodule {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ bounded_coordinate_submodule_1 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using one_mem_witt_evaluation_zero (K := K) (n := n) x, by
      funext i; simp⟩

theorem mul_mem_bounded_coordinate_submodule {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ bounded_coordinate_submodule_1 K n x e a) (hg : g ∈ bounded_coordinate_submodule_1 K n x e b) :
        f * g ∈ bounded_coordinate_submodule_1 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold bounded_coordinate_submodule_1 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t,
      witt_evaluation_submodule_mono x (le_of_eq ?_) (mul_mem_witt_evaluation_submodule x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem sum_mem_witt_evaluation_submodule {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ bounded_coordinate_submodule_1 K n x e γ) : ∑ i, f i ∈ witt_evaluation_submodule p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : bounded_coordinate_submodule_1 K n x e γ ≤ (witt_evaluation_submodule p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := mul_mem_witt_evaluation_submodule x hs (sum_pow_mem_witt_evaluation_submodule (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ witt_evaluation_submodule p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end uniform_ideal_estimate

open uniform_ideal_estimate in
theorem prime_field_polynomial_bound : sum_mem_witt_submodule_of_const_base_change := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_mem_witt_evaluation_submodule x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine weighted_eval_mem_filtration (bounded_coordinate_submodule_1 K n x e) (bounded_coordinate_submodule_mono x e) (one_mem_bounded_coordinate_submodule x e)
    (fun a b f g => mul_mem_bounded_coordinate_submodule x e) (fun v => (1 : Option η → ℝ) v.1.1 * exists_monic_division_degree_bound p v) _ ?_ Q k
    fun m hm => mem_iff_support_weight_le.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, witt_evaluation_submodule_mono x (le_of_eq (by simp [exists_monic_division_degree_bound]))
        (one_mem_witt_evaluation_zero (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by
        simpa [exists_monic_division_degree_bound] using witt_matrix_lift_bound (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end w_arith.V.SeparatingFormFamily

end

end
