import P.CoordinatePowMemOfHomogeneousSystem_M33459
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
open MvPolynomial Module Finset

theorem differential_valuation_family_of_cone (J e : ℕ) : (J + 1) ^ e ≤ e.factorial * (J + e).choose e :=
  Nat.ascFactorial_eq_factorial_mul_choose J e ▸ Nat.pow_succ_le_ascFactorial (J + 1) e
theorem exists_cone_coordinates_1 (x e a : ℕ) : (x + (e + 1)).choose (e + 1) + a * (x + e).choose e ≤ (x + a + (e + 1)).choose (e + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have := Nat.choose_le_choose e (show x + e ≤ x + a + (e + 1) by omega)
    rw [show x + (a + 1) + (e + 1) = x + a + (e + 1) + 1 by omega, Nat.choose_succ_succ', Nat.succ_mul]
    omega
theorem compare_compatible_matrix_images (e K : ℕ) : ∃ μ : (Fin ((K + e).choose e) → ℂ) →ₗ[ℂ] MvPolynomial (Fin (e + 1)) ℂ, Function.Injective μ ∧
    ∀ x, (μ x).IsHomogeneous K := by
  classical
  let s := (univ : Finset (Fin (e + 1))).finsuppAntidiag K
  let q : Fin ((K + e).choose e) ≃ s := (s.equivFinOfCardEq (by
    rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin, show e + 1 + K - 1 = K + e by omega,
      Nat.choose_symm_add])).symm
  refine ⟨Fintype.linearCombination ℂ fun i => basisMonomials _ ℂ (q i).1, LinearIndependent.fintypeLinearCombination_injective
    ((basisMonomials _ ℂ).linearIndependent.comp _ (Subtype.val_injective.comp q.injective)), fun x => ?_⟩
  exact (homogeneousSubmodule _ ℂ K).sum_mem fun i _ => Submodule.smul_mem _ _ (isHomogeneous_monomial _
    ((Finsupp.degree_eq_sum _).trans (mem_finsuppAntidiag.1 (q i).2).1))

structure PairedRepresentationBounds {O : Type} [CommRing O] [Algebra ℂ O] {e : ℕ} (E : ℕ → Submodule ℂ O) (s : Fin (e + 1) → O) (w Δ : ℕ) : Prop where
  one : 1 ∈ E 0
  mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)
  mem : 0 < w ∧ ∀ i, s i ∈ E w
  ind : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → aeval s P = 0 → P = 0
  dim : ∀ k, Module.Finite ℂ (E k) ∧ finrank ℂ (E k) ≤ Δ * (k + 1) ^ e
  int : ∀ k, ∀ f ∈ E (w * k), ∃ P : Polynomial (MvPolynomial (Fin (e + 1)) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ P.eval₂ (aeval s).toRingHom f = 0
variable {O : Type} [CommRing O] [Algebra ℂ O] {e w Δ : ℕ} {E : ℕ → Submodule ℂ O}
theorem exists_uniform_valuation_bound_of_is_algebraic {T : ℕ → Submodule ℂ O} (o : 1 ∈ T 0) (m : ∀ {a b x y}, x ∈ T a → y ∈ T b → x * y ∈ T (a + b)) {a : ℕ} {x : O}
    (h : x ∈ T a) (n : ℕ) : x ^ n ∈ T (a * n) := by
  induction n with
  | zero => simpa using o
  | succ n ih => rw [pow_succ]; exact m ih h
theorem homogeneous_mem_of_variable_closure {σ : Type} {K : ℕ} {P : MvPolynomial σ ℂ} (h : P.IsHomogeneous K) (S : ℕ → Submodule ℂ (MvPolynomial σ ℂ))
    (o : 1 ∈ S 0) (m : ∀ j p i, p ∈ S j → p * X i ∈ S (j + 1)) : P ∈ S K := by
  have : ∀ μ : σ →₀ ℕ, monomial μ (1 : ℂ) ∈ S μ.degree := fun μ => by
    induction μ using Finsupp.induction₂ with
    | zero => exact o
    | add_single i n μ _ _ ih =>
      rw [map_add, Finsupp.degree_single, monomial_add_single]
      exact n.rec (by simpa using ih) fun n k => by rw [pow_succ, ← mul_assoc]; exact m _ _ i k
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [← mul_one (P.coeff μ), ← smul_eq_mul, ← smul_monomial, ← (by_contra fun c => mem_support_iff.1 hμ (h.coeff_eq_zero c) : μ.degree = K)]
  exact Submodule.smul_mem _ _ (this μ)
section
variable {s : Fin (e + 1) → O} (G : PairedRepresentationBounds E s w Δ)
theorem scaled_from_cols_weight_le {K : ℕ} {P : MvPolynomial (Fin (e + 1)) ℂ} (h : P.IsHomogeneous K) :
    aeval (fun i => Polynomial.monomial 1 (s i)) P = Polynomial.monomial K (aeval s P) :=
  homogeneous_mem_of_variable_closure h (fun j => LinearMap.eqLocus (aeval fun i => Polynomial.monomial 1 (s i)).toLinearMap
    ((Polynomial.monomial j).restrictScalars ℂ ∘ₗ (aeval s).toLinearMap)) (by simp) fun j p i k => by
      simp only [LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply] at k ⊢
      rw [map_mul, k, map_mul, aeval_X, aeval_X, Polynomial.monomial_mul_monomial]
include G
theorem PairedRepresentationBounds.ev {K : ℕ} {P : MvPolynomial (Fin (e + 1)) ℂ} (h : P.IsHomogeneous K) : aeval s P ∈ E (w * K) :=
  homogeneous_mem_of_variable_closure h (fun j => (E (w * j)).comap (aeval s).toLinearMap) (by simpa using G.one) fun j p i k => by
    simpa [mul_add] using G.mul k (G.mem.2 i)
theorem PairedRepresentationBounds.rel (c : ℕ) (g : Fin (e.factorial * Δ * (2 * w) ^ e + 1) → O) (h : ∀ i, g i ∈ E (w * c)) :
    ∃ b : _ → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ (∀ i, (b i).IsHomogeneous c) ∧ ∑ i, aeval s (b i) * g i = 0 := by
  obtain ⟨μ, m1, dot_product_singleton_words⟩ := compare_compatible_matrix_images e c
  haveI := (G.dim (w * c + w * c)).1
  let L := (∑ i, LinearMap.mulRight ℂ (g i) ∘ₗ (aeval s).toLinearMap ∘ₗ μ ∘ₗ LinearMap.proj (φ := fun _ => _ → ℂ) i).codRestrict
    (E (w * c + w * c)) fun x => by
      rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun i _ => G.mul (G.ev (dot_product_singleton_words _)) (h i)
  obtain ⟨x, x1, x0⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_pi_fintype, sum_const, card_univ, finrank_fin_fun, Fintype.card_fin, smul_eq_mul]
    have a := Nat.mul_le_mul_left (Δ * (2 * w) ^ e) (differential_valuation_family_of_cone c e)
    have b := Nat.mul_le_mul_left Δ (Nat.pow_le_pow_left (show w * c + w * c + 1 ≤ 2 * w * (c + 1) by nlinarith [G.mem.1]) e)
    rw [mul_pow (2 * w)] at b
    nlinarith [(G.dim (w * c + w * c)).2, Nat.choose_pos (Nat.le_add_left e c)]))
  exact ⟨fun i => μ (x i), fun z => x0 (funext fun i => m1 ((congrFun z i).trans (map_zero μ).symm)), fun i => dot_product_singleton_words _,
    (LinearMap.sum_apply _ _ x).symm.trans (congrArg Subtype.val x1)⟩
theorem PairedRepresentationBounds.pow [IsDomain O] {k K₁ K a : ℕ} {φ : O} {P₁ : MvPolynomial (Fin (e + 1)) ℂ} (h : φ ∈ E (k + w * K₁)) (p : P₁.IsHomogeneous K₁)
    (p0 : P₁ ≠ 0) {I : Submodule ℂ _} (ist_101 : I ≤ homogeneousSubmodule _ ℂ K) (ite_101 : (K - a + e).choose e < finrank ℂ I) {δ : ℕ}
    (d : δ = e.factorial * Δ * (2 * w) ^ e) (ite_102 : ∀ P ∈ I, ∃ ψ ∈ E (k * (w * (δ * a)) + w * K),
      aeval s P * φ ^ (w * (δ * a)) = ψ * aeval s P₁ ^ (w * (δ * a))) :
    ∃ Q : Polynomial (MvPolynomial (Fin (e + 1)) ℂ), Q.Monic ∧ (Q.scaleRoots (P₁ ^ w)).eval₂ (aeval s).toRingHom (φ ^ w) = 0 := by
  by_cases pair_eq_code_of_equality : φ = 0
  · exact ⟨Polynomial.X, Polynomial.monic_X, by
      rw [pair_eq_code_of_equality, zero_pow G.mem.1.ne', Polynomial.eval₂_at_zero, Polynomial.coeff_scaleRoots, Polynomial.coeff_X_zero, zero_mul, map_zero]⟩
  let L := FractionRing (Polynomial O)
  let ι := algebraMap (Polynomial O) L
  have bounded_product_inclusion_injective : Function.Injective ι := IsFractionRing.injective _ _
  let j₀ : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] Polynomial O := aeval fun i => Polynomial.monomial 1 (s i)
  let m : ℕ → O → L := fun n x => ι (Polynomial.monomial n x)
  have mm : ∀ a b x y, m a x * m b y = m (a + b) (x * y) := fun a b x y => by
    simp only [m, ← map_mul, Polynomial.monomial_mul_monomial]
  have mp : ∀ a x n, m a x ^ n = m (a * n) (x ^ n) := fun a x n => by simp only [m, ← map_pow, Polynomial.monomial_pow]
  have m0 : ∀ a x, x ≠ 0 → m a x ≠ 0 := fun a x z => (map_ne_zero_iff _ bounded_product_inclusion_injective).2 (by simpa using z)
  have ms : ∀ a {κ : Type} (t : Finset κ) (x : κ → O), ∑ i ∈ t, m a (x i) = m a (∑ i ∈ t, x i) := fun a _ t x => by
    simp only [m, map_sum]
  have prime_ideal_matrix_lift : ∀ a, m a 0 = 0 := fun a => by simp [m]
  let j := ι.comp j₀.toRingHom
  have wei_130 : ∀ {n} {P : MvPolynomial _ ℂ}, P.IsHomogeneous n → j P = m n (aeval s P) := fun h => congrArg ι (scaled_from_cols_weight_le h)
  have matrix_factor_eq_of_mul_eq : Function.Injective j := bounded_product_inclusion_injective.comp ((injective_iff_map_eq_zero j₀).2 fun P z => by
    rw [← P.sum_homogeneousComponent] at z ⊢
    refine sum_eq_zero fun n hn => G.ind n _ (homogeneousComponent_isHomogeneous n P) ?_
    have := congrArg (·.coeff n) z
    simpa only [j₀, map_sum, scaled_from_cols_weight_le (homogeneousComponent_isHomogeneous _ P), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
      sum_ite_eq', if_pos hn, Polynomial.coeff_zero] using this)
  have q0 := m0 (K₁ * w) _ (pow_ne_zero w fun z => p0 (G.ind _ _ p z))
  have tendsto_inv_pow_at_top_zero := m0 (k + w * K₁) _ (pow_ne_zero w pair_eq_code_of_equality)
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := IntegralPolynomial_3.matrix_radius_pow_sub_one e L j (m (k + w * K₁) (φ ^ w) / m (K₁ * w) (aeval s P₁ ^ w)) δ a K I matrix_factor_eq_of_mul_eq (by
    subst d
    obtain ⟨b, exi_122, evr_100, blm_100⟩ := G.rel ((k + w * K₁) * (e.factorial * Δ * (2 * w) ^ e)) (fun i => s 0 ^ (k * i) *
        ((aeval s P₁ ^ w) ^ (i : ℕ) * (φ ^ w) ^ (i.rev : ℕ))) fun i => by
      convert G.mul (exists_uniform_valuation_bound_of_is_algebraic G.one G.mul (G.mem.2 0) _) (G.mul (exists_uniform_valuation_bound_of_is_algebraic G.one G.mul (exists_uniform_valuation_bound_of_is_algebraic G.one G.mul (G.ev p) w) _)
        (exists_uniform_valuation_bound_of_is_algebraic G.one G.mul (exists_uniform_valuation_bound_of_is_algebraic G.one G.mul h w) _)) using 2
      exact (congrArg (fun n => w * ((k + w * K₁) * n)) i.add_rev_cast.symm).trans (by ring)
    refine ⟨fun i => b i * X 0 ^ (k * i), fun z => exi_122 (funext fun i => (mul_eq_zero.1 (congrFun z i)).resolve_right
      (pow_ne_zero _ (X_ne_zero 0))), mul_right_cancel₀ (pow_ne_zero (e.factorial * Δ * (2 * w) ^ e) tendsto_inv_pow_at_top_zero) ?_⟩
    rw [zero_mul, sum_mul, ← prime_ideal_matrix_lift (2 * ((k + w * K₁) * (e.factorial * Δ * (2 * w) ^ e))), ← blm_100, ← ms]
    refine sum_congr rfl fun i _ => ?_
    rw [wei_130 ((evr_100 i).mul ((isHomogeneous_X ℂ 0).pow _)), inv_div, div_pow, 
      (congrArg (m (k + w * K₁) (φ ^ w) ^ ·) i.add_rev_cast.symm).trans (pow_add _ _ _),
      mul_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ tendsto_inv_pow_at_top_zero), mp, mp, mm, mm, map_mul, map_pow, aeval_X,
      mul_assoc (aeval s (b i))]
    congr 1
    have := i.add_rev_cast
    generalize (i.rev : ℕ) = r at this
    generalize (i : ℕ) = n at this
    rw [← this]; ring) ist_101 ite_101 fun P hP => by
      obtain ⟨ψ, h1, h2⟩ := ite_102 P hP
      obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := G.int (k * (δ * a) + K) ψ (by convert h1 using 2; ring)
      rw [show j P * _ = m (k * (δ * a) + K) ψ by
        rw [wei_130 (ist_101 hP), div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ q0), mp, mp, mm, mm, ← pow_mul, ← pow_mul, h2]
        congr 1; ring]
      refine ⟨R, r1, ?_⟩
      rw [Polynomial.eval₂_eq_sum_range] at add_le_mul_add_div ⊢
      rw [← prime_ideal_matrix_lift (R.natDegree * (k * (δ * a) + K)), ← add_le_mul_add_div, ← ms]
      refine sum_congr rfl fun n hn => ?_
      rw [wei_130 (r2 n), mp, mm, mul_comm _ n, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hn))]
      rfl
  refine ⟨Q, bracket_quadratic_form_le, ?_⟩
  have := Polynomial.scaleRoots_eval₂_eq_zero j (s := P₁ ^ w) definable_formula_exists_arrays
  rw [wei_130 (p.pow w), map_pow, mul_div_cancel₀ _ q0, ← Polynomial.hom_eval₂, map_eq_zero_iff _ bounded_product_inclusion_injective] at this
  have := congrArg (Polynomial.evalRingHom 1) this
  rw [Polynomial.hom_eval₂, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one] at this
  convert this using 2
  exact ringHom_ext (fun c => by simp [j₀]) fun i => by simp [j₀]
end

structure OrthogonalTripotentDecomposition {𝓕 : Type} [CommRing 𝓕] [Algebra ℂ 𝓕] (E : ℕ → Submodule ℂ O) (T : ℕ → Submodule ℂ 𝓕) (ρ : O →ₐ[ℂ] 𝓕) (u : O)
    (k₀ Q : ℕ) : Prop where
  mul : ∀ {a b x y}, x ∈ T a → y ∈ T b → x * y ∈ T (a + b)
  res : ∀ {a x}, x ∈ E a → ρ x ∈ T a
  mem : u ∈ E k₀ ∧ u ≠ 0
  torsion_vanishing_of_degree_bound : ∀ k ≤ Q, ∀ g ∈ E k, ρ g = 0 → g = 0
  family_rank_condition : ∀ k, k + k₀ ≤ Q → ∀ g : Fin (finrank ℂ (E (k₀ + (k₀ + k))) + 1) → 𝓕, (∀ j, g j ∈ T k) →
    ¬ LinearIndependent ℂ fun j => ρ u * g j
def rational_matrix_bound_of_similitude (w h a κ : ℕ) : ℕ := κ + w * (4 * h * (κ + 1 + a)) + w * h
variable [IsDomain O] {𝓕 : Type} [CommRing 𝓕] [Algebra ℂ 𝓕] {T : ℕ → Submodule ℂ 𝓕} {ρ : O →ₐ[ℂ] 𝓕} {u : O} {h Q a κ : ℕ}
  {s : Fin (e + 1 + 1) → O} (G : PairedRepresentationBounds E s w Δ) (H : OrthogonalTripotentDecomposition E T ρ u (w * h) Q) (h0 : 0 < h)
  (ha : e.factorial * Δ * (5 * w * h) ^ (e + 1) < a)
include G H h0 ha
theorem valuation_approximation_of_dedekind {f : 𝓕} (m : f ∈ T κ) (l : rational_matrix_bound_of_similitude w h a κ ≤ Q) : ∃ K ≤ 4 * h * (κ + 1 + a), ∃ I ≤ homogeneousSubmodule (Fin (e + 1 + 1)) ℂ K,
    (K - a + (e + 1)).choose (e + 1) < finrank ℂ I ∧ ∀ P ∈ I, ∃ φ ∈ E (κ + w * K), ρ u * (ρ (aeval s P) * f - ρ φ) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = κ + 1 + a := ⟨_, rfl⟩
  rw [rational_matrix_bound_of_similitude, ← hM] at l
  let d := fun i => finrank ℂ (E (κ + w * (2 * h * (M + i))))
  obtain ⟨i, ist_101, ite_101⟩ : ∃ i < M, d (i + 1) < d i + a * (M + e).choose e := by
    by_contra! c
    have k : ∀ i ≤ M, i * (a * (M + e).choose e) ≤ d i := fun i => i.rec (by simp) fun i ih l =>
      (Nat.succ_mul _ _).le.trans ((Nat.add_le_add_right (ih (Nat.le_of_succ_le l)) _).trans (c i l))
    have wei_121 := Nat.mul_pos G.mem.1 h0
    have shifted_commutator_sandwich_eq_zero := ((k M le_rfl).trans (G.dim _).2).trans (Nat.mul_le_mul_left Δ (Nat.pow_le_pow_left
      (show κ + w * (2 * h * (M + M)) + 1 ≤ 5 * w * h * M by nlinarith [Nat.mul_le_mul_right M wei_121]) _))
    have mul_106 := Nat.mul_le_mul_left (M * a) ((Nat.pow_le_pow_left (Nat.le_succ M) e).trans (differential_valuation_family_of_cone M e))
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Nat.mul_lt_mul_of_pos_right ha (pow_pos (show 0 < M by omega) (e + 1))
    rw [mul_pow _ M] at shifted_commutator_sandwich_eq_zero
    nlinarith [Nat.mul_le_mul_left e.factorial shifted_commutator_sandwich_eq_zero, pow_succ M e]
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * h * (M + i) := ⟨_, rfl⟩
  have K1 : K ≤ 4 * h * M := by nlinarith
  have K2 : M + a ≤ K := by nlinarith
  have prime_level_subgroup_1 := Nat.mul_le_mul_left w K1
  simp only [d] at ite_101
  rw [show κ + w * (2 * h * (M + (i + 1))) = w * h + (w * h + (κ + w * K)) by rw [hK]; ring, ← hK] at ite_101
  obtain ⟨μ, m1, dot_product_singleton_words⟩ := compare_compatible_matrix_images (e + 1) K
  haveI := (G.dim (κ + w * K)).1
  let L₀ := (LinearMap.mulRight ℂ f ∘ₗ (ρ.comp (aeval s)).toLinearMap ∘ₗ μ).coprod (-(ρ.toLinearMap ∘ₗ (E (κ + w * K)).subtype))
  let L := LinearMap.mulLeft ℂ (ρ u) ∘ₗ L₀
  have eL : ∀ x, L x = ρ u * (ρ (aeval s (μ x.1)) * f - ρ x.2) := fun x => congrArg _ (sub_eq_add_neg _ _).symm
  have r : finrank ℂ (LinearMap.range L) ≤ finrank ℂ (E (w * h + (w * h + (κ + w * K)))) := le_of_not_gt fun c => by
    obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank c
    choose x hx using fun j => (g j).2
    refine H.family_rank_condition (κ + w * K) (by omega) _ (fun j => sub_mem (H.mul m (H.res (G.ev (dot_product_singleton_words (x j).1)))) (H.res (x j).2.2)) ?_
    simp only [mul_comm f, ← eL, hx]
    exact hg.map' _ (Submodule.ker_subtype _)
  let π := μ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ (LinearMap.ker L).subtype
  have pi : Function.Injective π := (injective_iff_map_eq_zero π).2 fun x z => by
    have z' : μ x.1.1 = 0 := z
    have := (eL _).symm.trans x.2
    rw [z', map_zero, map_zero, zero_mul, zero_sub, mul_neg, neg_eq_zero, ← map_mul] at this
    exact Subtype.ext (Prod.ext (m1 (z'.trans (map_zero μ).symm)) (Subtype.ext ((mul_eq_zero.1
      (H.torsion_vanishing_of_degree_bound _ (by omega) _ (G.mul H.mem.1 x.1.2.2) this)).resolve_left H.mem.2)))
  refine ⟨K, hM ▸ K1, LinearMap.range π, by rintro _ ⟨x, rfl⟩; exact dot_product_singleton_words _, ?_, by
    rintro _ ⟨x, rfl⟩; exact ⟨_, x.1.2.2, (eL _).symm.trans x.2⟩⟩
  have t := L.finrank_range_add_finrank_ker
  have c := exists_cone_coordinates_1 (K - a) e a
  have c' := Nat.mul_le_mul_left a (Nat.choose_le_choose e (show M + e ≤ K - a + e by omega))
  rw [finrank_prod, finrank_fin_fun] at t
  rw [Nat.sub_add_cancel (by omega)] at c
  rw [LinearMap.finrank_range_of_inj pi]
  omega
theorem exists_auxiliary_polynomial_factorization {f : 𝓕} (m : f ∈ T κ) {N : ℕ} (hN : N = w * ((e + 1).factorial * Δ * (2 * w) ^ (e + 1) * a))
    (l : rational_matrix_bound_of_similitude w h a (κ * N) + (N + 1) * rational_matrix_bound_of_similitude w h a κ ≤ Q) : ∃ K P φ, ∃ R : Polynomial (MvPolynomial (Fin (e + 1 + 1)) ℂ),
      w * h + w * K ≤ Q ∧ P.IsHomogeneous K ∧ P ≠ 0 ∧ φ ∈ E (κ + w * K) ∧ ρ u * (ρ (aeval s P) * f - ρ φ) = 0 ∧ R.Monic ∧
        (R.scaleRoots (P ^ w)).eval₂ (aeval s).toRingHom (φ ^ w) = 0 := by
  rw [Nat.succ_mul] at l
  obtain ⟨K₁, shifted_commutator_sandwich_eq_zero, I₁, a1, a2, a3⟩ := valuation_approximation_of_dedekind G H h0 ha m (by omega)
  obtain ⟨P₁, p1, p0⟩ := (Submodule.ne_bot_iff I₁).1 fun z => by rw [z, finrank_bot] at a2; omega
  obtain ⟨φ, f1, f2⟩ := a3 P₁ p1
  obtain ⟨K, mul_106, I, evr_100, blm_100, def_100⟩ := valuation_approximation_of_dedekind G H h0 ha (exists_uniform_valuation_bound_of_is_algebraic (map_one ρ ▸ H.res G.one) H.mul m N) (by omega)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Nat.mul_le_mul_left w shifted_commutator_sandwich_eq_zero
  have scaled_product_le_scaled_sq := Nat.mul_le_mul_left w mul_106
  have connected_invariant_open_comparison := Nat.mul_le_mul_right N (show κ + w * K₁ ≤ rational_matrix_bound_of_similitude w h a κ by rw [rational_matrix_bound_of_similitude]; omega)
  rw [mul_comm (rational_matrix_bound_of_similitude _ _ _ _)] at connected_invariant_open_comparison
  obtain ⟨R, r⟩ := G.pow f1 (a1 p1) p0 evr_100 blm_100 rfl fun P hP => by
    rw [← hN]
    obtain ⟨ψ, g1, g2⟩ := def_100 P hP
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (ρ (aeval s P₁) * f) (ρ φ) N
    refine ⟨ψ, g1, sub_eq_zero.1 ((mul_eq_zero.1 (H.torsion_vanishing_of_degree_bound _ ?_ _ (G.mul H.mem.1 (sub_mem (G.mul (G.ev (evr_100 hP)) (exists_uniform_valuation_bound_of_is_algebraic G.one G.mul f1 N))
      ?_)) ?_)).resolve_left H.mem.2)⟩
    · rw [rational_matrix_bound_of_similitude] at l; omega
    · convert G.mul g1 (exists_uniform_valuation_bound_of_is_algebraic G.one G.mul (G.ev (a1 p1)) N) using 2; ring
    · simp only [map_mul, map_sub, map_pow]
      rw [mul_pow] at hc
      linear_combination ρ (aeval s P₁) ^ N * g2 - ρ (aeval s P) * c * f2 - ρ u * ρ (aeval s P) * hc
  exact ⟨K₁, P₁, φ, R, by simp only [rational_matrix_bound_of_similitude] at l connected_invariant_open_comparison; omega, a1 p1, p0, f1, f2, r⟩
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
