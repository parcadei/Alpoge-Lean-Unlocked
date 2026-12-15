import P.CharacteristicPhaseAction_M55994
import P.CoreCriterion_M55419
import P.ExistsBoundedCounterexampleCondition_M58526
import P.PolynomialFiltrationMonotone_M00631

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)

def witt_coordinate_polynomial {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩

private lemma witt_coordinate_jacobian {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (witt_coordinate_polynomial (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (witt_coordinate_polynomial (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, witt_coordinate_polynomial, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]

theorem witt_system_polynomial_identity {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    witt_system_polynomial (p := p) (witt_coordinate_polynomial (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold witt_system_polynomial
  rw [witt_coordinate_jacobian, map_pow, map_C]
  simp


section h_arg_4004
variable {σ R : Type} [CommRing R] (w : σ → ℕ)

private def polynomial_degree_subgroup (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := fun b hb => by simp at hb
  neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb)

private def mv_polynomial_complexity_filtration : Mri_100 (MvPolynomial σ R) where
  F := polynomial_degree_subgroup w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith

private lemma monotone_polynomial_filtration_1 : Monotone (mv_polynomial_complexity_filtration (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)

private lemma eq_zero_of_disjoint_weights {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ MultivariateCoefficients.weight_subgroup w N)
    (h2 : P ∈ polynomial_degree_subgroup w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith

end h_arg_4004

private lemma prod_pow_mem_filtration_2 {A α : Type} [CommRing A] (Ψ : Mri_100 A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (MultivariateCoefficients.pow_mem_complexity Ψ (hf i) (c i)) ih

private lemma filtered_evaluation_bound {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : Mri_100 A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (prod_pow_mem_filtration_2 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (prod_pow_mem_filtration_2 Ψ u (fun _ => s) hu c)

private def induced_vanishing_filtration {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))

private lemma split_by_complementary_predicates {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) :
    R = induced_vanishing_filtration keep R + induced_vanishing_filtration (fun b c => ¬ keep b c) R := by
  unfold induced_vanishing_filtration
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]

private lemma filtered_polynomial_eval_bound {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : Mri_100 A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (induced_vanishing_filtration keep R) ∈ Ψ.F X := by
  unfold induced_vanishing_filtration
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (filtered_evaluation_bound Ψ hK u g s ω hu hg b c _)

private lemma filtered_witt_bound_nat_cast {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : Mri_100 A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : filtered_witt_bound p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (filtered_witt_bound.exists_bounded_local_ideal_expansion : filtered_witt_bound p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _

private lemma filtered_witt_monomial_bound {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : Mri_100 A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, filtered_witt_bound p Ψ 0 γ m (y i))
    (i : Fin n) : filtered_witt_bound p Ψ 0 γ m (witt_vector_mv_polynomial_eval p K y (witt_coordinate_polynomial hn a i)) := by
  unfold witt_coordinate_polynomial
  split_ifs
  · simpa [witt_vector_mv_polynomial_eval] using hy i
  · have h1 := (filtered_witt_bound_nat_cast Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (filtered_witt_bound_nat_cast Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [witt_vector_mv_polynomial_eval, sub_eq_add_neg] using h1.add hΨ (h2.exi_106 hΨ)

private lemma relation_coeff_eq_variable_1 {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm fun _ : ι => m + 1) := by
  simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

private lemma eval_elimination_coordinate {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : AnalyticCoordinateData K (m + 1) ι) :
    Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K (fun _ : ι => m + 1)
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : RelationTerm (fun _ : ι => m + 1) => (exists_universal_support_polynomial p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => relation_coeff_eq_variable_1 m v.1.1 v.2
  simp only [Ari_102.Pri_101.PolynomialElimination_2.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]

private lemma map_witt_polynomial_eval_2 {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (witt_vector_mv_polynomial_eval p K y P) =
      witt_vector_mv_polynomial_eval p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl

private lemma witt_eval_coeff_congr {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (witt_vector_mv_polynomial_eval p K y P).coeff j = (witt_vector_mv_polynomial_eval p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (witt_vector_mv_polynomial_eval p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have h_loc_7969 : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (h_loc_7969 ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this

private lemma constant_coeff_witt_aeval {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (witt_vector_mv_polynomial_eval p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X]

private lemma graded_vanishing_evaluation {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → GradedVanishingFiltration (MvPolynomial (Fin n) K) n M) (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : MultivariatePolynomial_2.weighted_polynomial_relation_1 (siegel_family_bound p) w q) :
    eval₂ (aeval x₀).toRingHom g (weighted_coordinate_substitution p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (block_coordinate_index p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold weighted_coordinate_substitution
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have complex_coordinates : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, complex_coordinates]
  have height_bound_prod : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (siegel_family_bound p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have ten_101 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (siegel_family_bound p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (siegel_family_bound p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [height_bound_prod, ← ten_101]
  ring

private lemma sum_prime_powers_eq_refinement {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : Mat_100 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, exists_ring_maps_with_nilpotent_images p a l := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

private lemma var_mem_polynomial_degree_subgroup_neg_weight {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ polynomial_degree_subgroup w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private lemma constant_mem_polynomial_degree_subgroup_zero {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ polynomial_degree_subgroup w 0 := by
  intro b hb
  simp

private lemma cast_block_weight_eq_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (block_coordinate_index p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [block_coordinate_index]

private lemma cast_coordinate_weight_eq_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (block_coordinate_index p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [block_coordinate_index]
  split_ifs <;> simp

theorem graded_vanishing_filtration_bound (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → GradedVanishingFiltration (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : WittCoordinateLift p (Fin n) A) (v : Fin n × Fin m),
      (witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j =>
          pderiv j (witt_coordinate_polynomial hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * siegel_family_bound p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (witt_vector_mv_polynomial_eval p K x (witt_coordinate_polynomial hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ bounded_monomial_subspace p K n m)
    (hlo_166 : ∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ D * p ^ m) (hw : weighted_polynomial_relation_1 (siegel_family_bound p) w q)
    (h_mem_816 : ∀ b, (∃ i, Finsupp.weight (block_coordinate_index p i) b < L * p ^ m) →
      (weighted_coordinate_substitution p K D w (witt_system_polynomial (p := p) (witt_coordinate_polynomial hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (map_of_equiv_add_smul p m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (reindex_integral_polynomial_model p K e m D q)).support,
      exists_ring_maps_with_nilpotent_images p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := witt_coordinate_polynomial (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := weighted_coordinate_substitution p K D w (witt_system_polynomial (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := reindex_integral_polynomial_model p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : WittCoordinateLift p ι A),
      algebraMap K A c ^ (2 * w) * Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (witt_vector_mv_polynomial_eval p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (witt_system_polynomial (p := p) f) =
        algebraMap K A c := by
      rw [hf, witt_system_polynomial_identity, aeval_C]
      rfl
    have dif_105 : (witt_vector_mv_polynomial_eval p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← constant_coeff_witt_aeval]
      exact hΔ
    rw [hR, graded_vanishing_evaluation D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← dif_105]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold reindex_integral_polynomial_model
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_loc_25116 : ∀ P : MvPolynomial (Fin n) K,
        Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => coordinate_relation_term_3 m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_rename]
      rfl
    have h0 : ∀ i, Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K (fun _ : ι => m + 1) y
        (X (coordinate_relation_term_3 m i)) = (y i).coeff 0 := fun i => by
      rw [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K (fun _ : ι => m + 1) y
        (X (coordinate_relation_term_1 m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, h_loc_25116]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set h_loc_18602 := induced_vanishing_filtration (fun b c' => μ b c' ≤ N) R with h_loc_14013
  set h_loc_18303 := induced_vanishing_filtration (fun b c' => ¬ μ b c' ≤ N) R with h_arg_5351
  have hsplit : R = h_loc_18602 + h_loc_18303 := split_by_complementary_predicates _ R
  set U := exists_universal_support_polynomial p (fun _ : ι => m + 1) K with hU
  set ω : RelationTerm (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → AnalyticCoordinateData K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → AnalyticCoordinateData K (m + 1) ι :=
    fun v => (witt_vector_mv_polynomial_eval p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have h_mem_1589 : ∀ i, filtered_witt_bound p (MultivariateCoefficients.weighted_polynomial_filtration_3 ω) 0 1 m (U (e.symm i)) ∧
      filtered_witt_bound p (mv_polynomial_complexity_filtration ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, relation_coeff_eq_variable_1 m _ (by omega)]
    · exact MultivariateCoefficients.polynomial_filtration_monotone_1 ω (le_of_eq (by simp [hω]))
        (MultivariateCoefficients.variable_mem_weight_piece (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact monotone_polynomial_filtration_1 ω (le_of_eq (by simp [hω]))
        (var_mem_polynomial_degree_subgroup_neg_weight (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have h_loc_22799 : ∀ i, filtered_witt_bound p (MultivariateCoefficients.weighted_polynomial_filtration_3 ω) 0 1 m
      (witt_vector_mv_polynomial_eval p K (fun i => U (e.symm i)) (f i)) := fun i =>
    filtered_witt_monomial_bound _ (MultivariateCoefficients.polynomial_filtration_monotone_1 ω) hn _ 1 _ (fun i => (h_mem_1589 i).1) i
  have h_loc_24014 : ∀ i, filtered_witt_bound p (mv_polynomial_complexity_filtration ω) 0 (-1) m
      (witt_vector_mv_polynomial_eval p K (fun i => U (e.symm i)) (f i)) := fun i =>
    filtered_witt_monomial_bound _ (monotone_polynomial_filtration_1 ω) hn _ (-1) _ (fun i => (h_mem_1589 i).2) i
  have hg1 : ∀ v, g v ∈ (MultivariateCoefficients.weighted_polynomial_filtration_3 (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using h_loc_22799 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (mv_polynomial_complexity_filtration (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using h_loc_24014 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (MultivariateCoefficients.weighted_polynomial_filtration_3 (R := K) ω).F 1 := fun i => by
    simpa using (h_mem_1589 i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (mv_polynomial_complexity_filtration (R := K) ω).F (-1) := fun i => by
    simpa using (h_mem_1589 i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (AnalyticCoordinateData K (m + 1) ι) k ∈ (MultivariateCoefficients.weighted_polynomial_filtration_3 (R := K) ω).F 0 :=
    fun k => MultivariateCoefficients.constant_mem_weight_subgroup ω k
  have hK2 : ∀ k : K, algebraMap K (AnalyticCoordinateData K (m + 1) ι) k ∈ (mv_polynomial_complexity_filtration (R := K) ω).F 0 :=
    fun k => constant_mem_polynomial_degree_subgroup_zero ω k
  have h_loc_7919 : Q ∈ MultivariateCoefficients.weight_subgroup (R := K) ω N := by
    intro b hb
    have h1 := polynomial_specialization_condition_holds_8 p K ι n e m D q hq hlo_166 b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, sum_prime_powers_eq_refinement]
      calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have hlo_118 : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, eval_elimination_coordinate]
  have hle : eval₂ (aeval u).toRingHom g h_loc_18602 ∈ (MultivariateCoefficients.weighted_polynomial_filtration_3 (R := K) ω).F N :=
    filtered_polynomial_eval_bound _ (MultivariateCoefficients.polynomial_filtration_monotone_1 ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have h_mem_1437 : eval₂ (aeval u).toRingHom g h_loc_18303 ∈ (MultivariateCoefficients.weighted_polynomial_filtration_3 (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g h_loc_18303 =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g h_loc_18602 := by
      rw [← hlo_118, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (MultivariateCoefficients.weighted_polynomial_filtration_3 (R := K) ω).mul (hK1 (c ^ (2 * w))) h_loc_7919
    rw [zero_add, map_pow] at this
    exact this
  have h_mem_2055 : eval₂ (aeval u).toRingHom g h_loc_18303 ∈ (mv_polynomial_complexity_filtration (R := K) ω).F (-(N + 1)) := by
    refine filtered_polynomial_eval_bound _ (monotone_polynomial_filtration_1 ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have h_loc_8495 : eval₂ (aeval u).toRingHom g h_loc_18303 = 0 := eq_zero_of_disjoint_weights ω h_mem_1437 h_mem_2055
  set P : WittCoordinateLift p ι (Pol_101 (AnalyticCoordinateData K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (AnalyticCoordinateData K (m + 1) ι))) l k) *
        exists_universal_support_polynomial p (fun _ : Unit => m + 1) (AnalyticCoordinateData K (m + 1) ι) k with hP
  set τ := Ari_102.Pri_101.PolynomialElimination_2.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have h_loc_6334 : map_of_equiv_add_smul p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set h_loc_903 : Fin n → Pol_101 (AnalyticCoordinateData K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with h_loc_7042
  set h_loc_10545 : Fin n × Fin m → Pol_101 (AnalyticCoordinateData K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (witt_vector_mv_polynomial_eval p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with h_lt_626
  have h_loc_22393 : ∀ v : RelationTerm (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) h_loc_903).toRingHom h_loc_10545 X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval h_loc_903 P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((exists_universal_support_polynomial p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [relation_coeff_eq_variable_1 m _ (Nat.succ_pos m)]
      exact h_loc_22393 ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((witt_vector_mv_polynomial_eval p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, map_witt_polynomial_eval_2 τ]
      refine witt_eval_coeff_congr m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, relation_coeff_eq_variable_1 m _ (by omega)]
      exact h_loc_22393 _
  have h_loc_20821 : eval₂ (aeval (R := K) h_loc_903).toRingHom h_loc_10545 h_loc_18303 = 0 := by rw [← hcomp, h_loc_8495, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) h_loc_903).toRingHom h_loc_10545 h_loc_18602 := by
    rw [key _ P, hsplit, eval₂_add, h_loc_20821, add_zero]
  set h_loc_7676 : RelationTerm (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with h_arg_10514
  set Ψ := MultivariateCoefficients.weighted_polynomial_filtration_3 (R := AnalyticCoordinateData K (m + 1) ι) h_loc_7676 with hΨ
  have h_mono_7 : Monotone Ψ.F := MultivariateCoefficients.polynomial_filtration_monotone_1 h_loc_7676
  have hPb : ∀ l, filtered_witt_bound p Ψ 0 1 m (P l) := by
    intro l
    refine filtered_witt_bound.add h_mono_7 (fun j _ => ?_) (filtered_witt_bound.pol_100 h_mono_7 fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact h_mono_7 (by positivity) (MultivariateCoefficients.constant_mem_weight_subgroup h_loc_7676 _)
    · have h1 : filtered_witt_bound p Ψ 0 1 m (exists_universal_support_polynomial p (fun _ : Unit => m + 1) (AnalyticCoordinateData K (m + 1) ι) k) := by
        intro j hj
        rw [relation_coeff_eq_variable_1 m _ (show j < m + 1 by omega)]
        exact h_mono_7 (le_of_eq (by simp [h_arg_10514]))
          (MultivariateCoefficients.variable_mem_weight_piece h_loc_7676 ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (filtered_witt_bound_nat_cast Ψ h_mono_7 m (a l)).mul h_mono_7 h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have h_mem_1842 : ∀ i, h_loc_903 i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have h_loc_19339 : ∀ k : K, algebraMap K (Pol_101 (AnalyticCoordinateData K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact MultivariateCoefficients.constant_mem_weight_subgroup h_loc_7676 _
  have h_mem_819 : ∀ v, h_loc_10545 v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with wed_100
    · have h : witt_vector_mv_polynomial_eval p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [wed_100, hf]
        simp [witt_coordinate_polynomial, witt_vector_mv_polynomial_eval, hz]
      change (witt_vector_mv_polynomial_eval p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : witt_vector_mv_polynomial_eval p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (AnalyticCoordinateData K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (AnalyticCoordinateData K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [witt_coordinate_polynomial, ← hz, wed_100, ite_false, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (witt_vector_mv_polynomial_eval p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact MultivariateCoefficients.constant_mem_weight_subgroup h_loc_7676 _
  have hbound : eval₂ (aeval (R := K) h_loc_903).toRingHom h_loc_10545 h_loc_18602 ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine filtered_polynomial_eval_bound Ψ h_mono_7 h_loc_19339 h_loc_903 h_loc_10545 1 _ h_mem_1842 h_mem_819 _ R _ fun b hb c' _ hk => ?_
    have szp_100 : ∀ i, L * p ^ m ≤ Finsupp.weight (block_coordinate_index p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (h_mem_816 b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (block_coordinate_index p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (block_coordinate_index p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => szp_100 i
    have hsum' : (Finsupp.weight (block_coordinate_index p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (block_coordinate_index p i) b : ℤ) := by exact_mod_cast hsum
    rw [← cast_coordinate_weight_eq_sum]
    rw [hμ] at hk
    simp only at hk
    rw [← cast_block_weight_eq_sum] at hk
    linarith
  intro I hI
  rw [h_loc_6334] at hI
  have eva_108 : (eval₂ (aeval (R := K) h_loc_903).toRingHom h_loc_10545 h_loc_18602).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (AnalyticCoordinateData K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 eva_108)
  have h_loc_23830 : Finsupp.weight h_loc_7676 I = exists_ring_maps_with_nilpotent_images p I () := by
    rw [h_arg_10514, sum_prime_powers_eq_refinement]
    simp
  rw [h_loc_23830, hN] at hmem
  push_cast at hmem ⊢
  linarith

end w_arith.FixedDegree_1
