import P.CommonFormallyEtaleHypersurfaceChart_M47699
import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488
import P.MemBinaryWeightFiltrationOfLe_M67784

section

noncomputable section
namespace w_arith.V.is_adapted_family
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def weighted_witt_fraction_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (AnalyticCoordinateData K n (α ⊕ β)), 𝒳 ≤ weight_filtration_1 p _ K 1 k ∧ 𝒳 ≤ weight_filtration_1 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 k,
        sum_coordinate_data p K n den ^ E * (Q - left_coordinate_data p K n u ^ a * B) ∈
      associated_submodule_2 p K n k (rel p K n den num) * weight_filtration_1 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      sum_coordinate_data p K n den ^ E * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ associated_submodule_2 p K n k (rel p K n den num)) * weight_filtration_1 p _ K 1 k

def witt_homogeneous_certificate (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → AnalyticCoordinateData K n (α ⊕ β)) (A : Fin m → AnalyticCoordinateData K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ weight_filtration_1 p _ K τ γ ∧ P i ∈ weight_filtration_1 p _ K 1 k ∧ R i ∈ weight_filtration_1 p _ K 1 k ∧ A i ∈ weight_filtration_1 p _ K 1 k ∧
      flag_vanishing_condition p K n den num (P i - left_coordinate_data p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    flag_vanishing_condition p K n den num (sum_coordinate_data p K n den * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure ArithmeticCoordinateBounds {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : number_field_log_bound F ≤ ρ * J
  small : ∀ g, lie_hom_of_commutator (c g) ≤ ρ * J
  size : ∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k
  det_den_ne_zero : eval_nested_mv_polynomial c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_nested_mv_polynomial c (z ∘ .inl) den * z (.inr l) = eval_nested_mv_polynomial c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ derivation_finset_prod M ≤ k * J

def TwistedHolomorphicRepresentation {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, lie_hom_of_commutator (H.coeff a) ≤ r) ∧ eval y H = 0

def ModelLiftingPrinciples : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def bounded_common_denominator : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ lie_hom_of_commutator (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def integer_log_size_infinite_place_laws : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ number_field_log_bound F ∧ ∀ x y : 𝓞 F,
  lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y ∧ lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 ∧ lie_hom_of_commutator (-x) = lie_hom_of_commutator x ∧ 0 ≤ lie_hom_of_commutator x ∧
  (y ≠ 0 → lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y) ∧ ht (x : F) ≤ lie_hom_of_commutator x ∧
  derivation_finset_prod (Algebra.norm ℤ x) ≤ finrank ℚ F * lie_hom_of_commutator x ∧
  (x ≠ 0 → derivation_finset_prod (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (lie_hom_of_commutator x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n

abbrev parameter_index_type (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def auxiliary_relation_polynomial {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (parameter_index_type α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev IndependentTriple (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev pol_104 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def IndependentTriple.exists_denominator_of_polynomial_relation {ι φ : Type} (f : φ) (s : Bool) : IndependentTriple ι φ :=
  .inr (.inl (f, if s then 1 else 0))
def IndependentTriple.exists_torsion_scalar_translate {σ ν φ : Type} (o : Option σ) : IndependentTriple (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def triple_coordinate_term {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : IndependentTriple ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (IndependentTriple.exists_denominator_of_polynomial_relation f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def CompatiblePolynomialPresentation {γ ι ζ φ : Type} [Fintype φ] (𝒜 : SeparatingFormFamily γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    (num : pol_104 ζ φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R),
    (IsUnit (eval_nested_mv_polynomial c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → eval_polynomial_mv_polynomial c t Θ 𝒜.W = 0 →
      let D := eval_nested_mv_polynomial c t 𝒜.D
      let β := fun f => eval_polynomial_mv_polynomial c t Θ (𝒜.β f)
      (IsUnit (eval_nested_mv_polynomial c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (IndependentTriple.exists_denominator_of_polynomial_relation f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (triple_coordinate_term A x D β 2 true)) ∧
      eval_nested_mv_polynomial c' x den * x (.inl none) ^ e * ∏ f, β f =
        eval_nested_mv_polynomial c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * triple_coordinate_term A x D β 2 true ∧
      (IsUnit (eval_nested_mv_polynomial c' x den) → ∀ w : pol_104 ζ φ → R,
          (∀ l, eval_nested_mv_polynomial c' x den * w l = eval_nested_mv_polynomial c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (IndependentTriple.exists_denominator_of_polynomial_relation f s) * eval_polynomial_mv_polynomial c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * triple_coordinate_term A x D β 2 true =
          x (.inr (.inr 0)) * (triple_coordinate_term A x D β 3 false + w none * triple_coordinate_term A x D β 2 true))

end w_arith.V.is_adapted_family

end

end

section

noncomputable section
namespace w_arith.V.is_adapted_family.witt_discriminant_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V

variable {p : ℕ} [Fact p.Prime]

def witt_ghost_component (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem witt_coordinate_eq_frobenius_pow {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_ghost_component p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def integral_model_variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : AnalyticCoordinateData K n ι :=
  (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def constant_arity_term {ι : Type} (hn : 0 < n) (l : ι) : RelationTerm fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem universal_polynomial_coeff_zero {ι : Type} (hn : 0 < n) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = X (constant_arity_term hn l) := by
  simp [exists_universal_support_polynomial, hn, constant_arity_term]

omit [Fact p.Prime] in
theorem eval_universal_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : WittCoordinateLift p ι S)
    (l : ι) :
    ev K _ x ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [universal_polynomial_coeff_zero hn]
  exact ev_variable (K := K) x _

theorem eval_witt_coordinate {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : WittCoordinateLift p ι S)
    (l : ι) :
    ev K _ x (integral_model_variable p K n l) = witt_ghost_component p n S (x l) := by
  rw [integral_model_variable, map_pow, eval_universal_coeff_zero hn, witt_coordinate_eq_frobenius_pow]

theorem coordinate_weight_bound {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    integral_model_variable p K n l ∈ weight_filtration_1 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [integral_model_variable, universal_polynomial_coeff_zero hn, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [exists_monic_division_degree_bound, constant_arity_term, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem coordinate_mem_weight_filtration_1 {ι : Type} (hn : 0 < n) (l : ι) :
    integral_model_variable p K n l ∈ weight_filtration_1 p (fun _ : ι => n) K 1 1 :=
  coordinate_weight_bound hn 1 l

theorem mem_binary_padic_weight_filtration_of_le {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : AnalyticCoordinateData K n ι} (h : A ∈ weight_filtration_1 p _ K ω a)
    (hab : a ≤ b) :
    A ∈ weight_filtration_1 p _ K ω b :=
  mem_iff_support_weight_le.2 fun c hc => (mem_iff_support_weight_le.1 h c hc).trans hab

theorem mem_weight_filtration_of_le_3 {ι : Type} {ω : ι → ℝ} {A : AnalyticCoordinateData K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ weighted_polynomial_subspace p _ K 1 c) : A ∈ weight_filtration_1 p _ K ω (t₀ * c) := by
  refine Alg_101.meb_100 (ω' := fun _ => t₀) hω le_rfl (mem_iff_support_weight_le.2 fun a ha => le_of_eq ?_)
  rw [← mem_weighted_polynomial_subspace_iff.1 h a ha]
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem fin_prod_mem_weight_filtration_mul {ι α : Type} (s : Finset α) (A : α → AnalyticCoordinateData K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ weight_filtration_1 p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ weight_filtration_1 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem witt_evaluation_constant_coefficient {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : WittCoordinateLift p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (witt_vector_mv_polynomial_eval p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (witt_vector_mv_polynomial_eval p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
    · simp [witt_vector_mv_polynomial_eval, eval_universal_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem witt_eval_specialize {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    witt_vector_mv_polynomial_eval p K x (specialize c F) = eval_nested_mv_polynomial
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (witt_vector_mv_polynomial_eval p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [witt_vector_mv_polynomial_eval, eval_nested_mv_polynomial]
  exact DFunLike.congr_fun h F

theorem eval_witt_eq_aeval_frobenius {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : WittCoordinateLift p ι S)
    (h : MvPolynomial ι K) : ev K _ x (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K h) =
        aeval (fun l => witt_ghost_component p n S (x l)) h := by
  have : (ev K _ x).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K) = aeval fun l => witt_ghost_component p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, aeval_X]
    show ev K _ x (integral_model_variable p K n l) = _
    exact eval_witt_coordinate hn x l
  exact DFunLike.congr_fun this h

theorem coeff_pow_mem_weight_filtration [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weight_filtration_1 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((witt_ghost_component p n (AnalyticCoordinateData K n α)).comp (WittVector.map (algebraMap K (AnalyticCoordinateData K n α))))
        (fun a => integral_model_variable p K n a) F := by
    rw [← witt_coordinate_eq_frobenius_pow, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((witt_ghost_component p n (AnalyticCoordinateData K n α)).comp (WittVector.map (algebraMap K (AnalyticCoordinateData K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [witt_coordinate_eq_frobenius_pow, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => pow_mem_weight_filtration_4 (coordinate_mem_weight_filtration_1 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def exists_homogeneous_extension (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem degree_le_mul_of_mem_support {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem homogenize_is_homogeneous {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (exists_homogeneous_extension e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degree_le_mul_of_mem_support he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_weighted_homogenization_1 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (exists_homogeneous_extension e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [exists_homogeneous_extension, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degree_le_mul_of_mem_support he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogeneous_extension_ne_zero_1 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    exists_homogeneous_extension e h ≠ 0 := by
  intro H
  have := aeval_weighted_homogenization_1 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem witt_evaluation_lift_existence {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : AnalyticCoordinateData K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : WittCoordinateLift p (α ⊕ β) S),
      (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) den * x (.inr l) = witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    flag_vanishing_condition p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have is_unit_of_matrix_base_change : ∀ F, witt_vector_mv_polynomial_eval p K (WittCoordinateLift.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) F) := by
    intro F
    have : witt_vector_mv_polynomial_eval p K (WittCoordinateLift.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
      · simp [witt_vector_mv_polynomial_eval, WittCoordinateLift.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (WittCoordinateLift.map (j : S →+* AlgebraicClosure S) x)
    (by rw [is_unit_of_matrix_base_change, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, ← hrel l, map_mul]; rfl)
  rw [← map_coordinate_eval] at key
  exact hj (by rw [key, map_zero])

theorem cancel_inverse_factors {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem witt_coeff_zero_ne_zero_of_mul_eq_one {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem torsion_translate_injective {σ ν φ : Type} :
    Function.Injective (IndependentTriple.exists_torsion_scalar_translate (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [IndependentTriple.exists_torsion_scalar_translate]

def optional_variable_index_1 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → IndependentTriple ι φ ⊕ pol_104 ζ φ
  | none => .inl (IndependentTriple.exists_denominator_of_polynomial_relation f s)
  | some i => .inr (some (f, s, i))

theorem variable_inclusion_injective {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (optional_variable_index_1 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [optional_variable_index_1]

section DifferentialExactness
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def extend_coordinate_data (j : Fin 4) (s : Bool) (R' : φ → AnalyticCoordinateData K n (Option ζ)) :
    AnalyticCoordinateData K n (IndependentTriple ι φ ⊕ pol_104 ζ φ) :=
  ∑ f, integral_model_variable p K n (.inl (.inr (.inl (f, j)))) * pull p K n (optional_variable_index_1 s f) (R' f)

def extend_coordinate_data_1 (R' : φ → AnalyticCoordinateData K n (Option ζ)) : AnalyticCoordinateData K n (IndependentTriple ι φ ⊕ pol_104 ζ φ) :=
  integral_model_variable p K n (.inl (.inr (.inr 1))) * extend_coordinate_data p K n 2 true R'

def combine_coordinate_data (R' : φ → AnalyticCoordinateData K n (Option ζ)) : AnalyticCoordinateData K n (IndependentTriple ι φ ⊕ pol_104 ζ φ) :=
  extend_coordinate_data p K n 3 false R' + integral_model_variable p K n (.inr none) * extend_coordinate_data p K n 2 true R'

def lift_analytic_coordinates {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ IndependentTriple (σ ⊕ ν) φ) ℤ)
    (A' : AnalyticCoordinateData K n (Option σ)) : AnalyticCoordinateData K n (IndependentTriple (σ ⊕ ν) φ) :=
  (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n IndependentTriple.exists_torsion_scalar_translate A'
end DifferentialExactness

end w_arith.V.is_adapted_family.witt_discriminant_condition

namespace w_arith.V.is_adapted_family
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V witt_discriminant_condition

end w_arith.V.is_adapted_family

end

end

section

noncomputable section
namespace w_arith.V.is_adapted_family
open MvPolynomial

namespace bounded_degree_numerator_representation

theorem eval_rat_func_x {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    eval_nested_mv_polynomial c x (X v) = Sum.elim c x v := by
  simp [eval_nested_mv_polynomial]

theorem nested_evaluation_eq {γ ι ζ φ : Type} (𝒜 : SeparatingFormFamily γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : eval_polynomial_mv_polynomial c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c t Θ q = eval_nested_mv_polynomial c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = eval_nested_mv_polynomial c t (-𝒜.W.coeff 0) := by
    rw [eval_polynomial_mv_polynomial, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, eval_polynomial_mv_polynomial, Polynomial.eval₂_at_apply]

theorem mul_eq_iff_of_unit_relation {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem mul_eq_iff_cleared_equation {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mul_eq_iff_of_unit_relation hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end bounded_degree_numerator_representation

end w_arith.V.is_adapted_family

end

end
