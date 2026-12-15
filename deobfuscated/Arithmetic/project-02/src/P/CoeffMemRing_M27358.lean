import P.ModelLiftingPrinciples_M15797
import P.ExistsScalarModKerSq_M45558

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition

open OppositeUnipotentFactorization PolynomialHomogenization_1 prime_ideal_bound_1 IntegralPolynomialValues

variable {L : Type} [Field L] {g : ℕ}

private theorem aeval_pair_mem {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem map_bivariate_aeval_1 {T : Type} [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have wed_100 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, wed_100]
  have wed_100 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, wed_100]
  rfl

private theorem coeff_mem_ring {R : Type} [CommRing R] (C : FixedPairDecomposition R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem binary_eval_mem {R : Type} [CommRing R] (C : FixedPairDecomposition R g) {a : ℕ} (b : Fin a → R) : C.fif_100 b ∈ C.ring :=
  C.ring.add_mem (coeff_mem_ring C _) (C.ring.sum_mem fun _ _ => smul_mem_subalgebra _ _ (coeff_mem_ring C _))

private theorem laurent_condition_of_normalized_gap_basis_1 {R : Type} [CommRing R] {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {a : ℕ} (ha : 2 * g ≤ a)
    (b : Fin a → R) : laurent_series_condition a (C.fif_100 b) := by
  have key : ∀ n ≤ -(a : ℤ), (∑ h, b h • C.f h).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have := h.2
    rw [HahnSeries.coeff_smul, FinsuppSpan_2.coeff_neg_eq_kronecker_delta hC (FinsuppSpan_2.not_gap_of_two_genus_le hC (by omega))]
    split_ifs with h'
    · omega
    · rw [smul_zero]
  have hf := FinsuppSpan_2.laurent_condition_of_not_mem hC ha
  refine ⟨?_, fun n hn => ?_⟩
  · rw [FixedPairDecomposition.fif_100, HahnSeries.coeff_add, hf.1, key _ le_rfl, add_zero]
  · rw [FixedPairDecomposition.fif_100, HahnSeries.coeff_add, hf.2 n hn, key _ hn.le, add_zero]

private theorem binary_eval_eq_sum (C : FixedPairDecomposition L g) {a : ℕ} (b : Fin a → L) :
    (⟨C.fif_100 b, binary_eval_mem C b⟩ : C.ring) = pair_component C a + ∑ j, b j • pair_component C j := by
  apply Subtype.ext
  simp only [FixedPairDecomposition.fif_100, pair_component, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus_1.laurent_series_smul_eq_mul]
  exact (Algebra.smul_def _ _).symm

private theorem polynomial_bound_of_matrix_local_bound {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : matrix_local_bound a b y z F) : laurent_polynomial_relation a b y z F :=
  ⟨h.2, fun i j => by rw [h.1, HahnSeries.coeff_zero]⟩

private theorem laurent_product_order_bound (hS : BoundedPolynomialPresentation) (h_mem_1570 : finite_polynomial_family) {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : L⸨X⸩} (hy : laurent_series_condition a y) (hz : laurent_series_condition b z)
    (h_loc_14410 : y ∈ C.ring) (hzC : z ∈ C.ring) {F : MvPolynomial (Fin 2) L} (hF : laurent_polynomial_relation a b y z F) :
    matrix_local_bound a b y z F := by
  obtain ⟨G, hG⟩ := (hS.relation L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_loc_14410 hzC
  rwa [(h_mem_1570 L a b y z ha hb hab hy hz).1.unique hF (polynomial_bound_of_matrix_local_bound hG)]

private theorem laurent_condition_add_mul {R : Type} [CommRing R] {P q r : ℕ} {w y f : R⸨X⸩}
    (hw : ∀ n < -(P : ℤ), w.coeff n = 0) (hy : laurent_series_condition q y) (hf : laurent_series_condition r f) (hP : P < q + r) :
    laurent_series_condition (q + r) (w + y * f) := by
  have hm := FinsuppSpan_2.laurent_series_condition_mul hy hf
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hm.1, hw _ (by push_cast; omega), zero_add]
  · rw [HahnSeries.coeff_add, hm.2 n hn, hw _ (by omega), zero_add]

private theorem prime_ideal_of_principal_kernel [IsAlgClosed L] (hSR : is_search_approximation) {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : C.ring} (hy : laurent_series_condition a y.1)
    (hz : laurent_series_condition b z.1) {F : MvPolynomial (Fin 2) L} (hF : matrix_local_bound a b y.1 z.1 F) (χ : C.ring →ₐ[L] L)
    (h : MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0) :
    ∃ y₀ ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2 :=
  ⟨_, by simp [RingHom.mem_ker], (((hSR L g a b C y z F hC ha hb hab hy hz hF).2 χ).1 h).2⟩

private theorem pair_component_linear_expansion {C : FixedPairDecomposition L g} (χ : C.ring →ₐ[L] L) {y₀ : C.ring} (hy₀ : y₀ ∈ RingHom.ker χ)
    (exists_det_difference_representation : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) (c : ℕ → L)
    (hc : ∀ j, pair_component C j - algebraMap L C.ring (χ (pair_component C j)) - algebraMap L C.ring (c j) * y₀ ∈
      RingHom.ker χ ^ 2)
    {a : ℕ} (τ : Fin a → L) (hk : c a + ∑ j : Fin a, c j * τ j ≠ 0) :
    RingHom.ker χ ≤ Ideal.span {(pair_component C a + ∑ j, τ j • pair_component C j) -
      algebraMap L C.ring (χ (pair_component C a + ∑ j, τ j • pair_component C j))} ⊔ RingHom.ker χ ^ 2 := by
  refine ker_le_span_add_square_of_congr χ hy₀ exists_det_difference_representation hk ?_
  set e : ℕ → C.ring := fun j => pair_component C j - algebraMap L C.ring (χ (pair_component C j)) with he
  have hs : ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) =
      ∑ j : Fin a, τ j • pair_component C j - algebraMap L C.ring (∑ j : Fin a, τ j * χ (pair_component C j)) -
        algebraMap L C.ring (∑ j : Fin a, c j * τ j) * y₀ := by
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Algebra.smul_def, map_mul]
    ring
  have wed_100 : χ (pair_component C a + ∑ j, τ j • pair_component C j) =
      χ (pair_component C a) + ∑ j : Fin a, τ j * χ (pair_component C j) := by
    simp [map_sum]
  have key : (pair_component C a + ∑ j, τ j • pair_component C j) -
      algebraMap L C.ring (χ (pair_component C a + ∑ j, τ j • pair_component C j)) -
        algebraMap L C.ring (c a + ∑ j : Fin a, c j * τ j) * y₀ =
      (e a - algebraMap L C.ring (c a) * y₀) +
        ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) := by
    rw [hs, wed_100]
    simp only [he, map_add]
    ring
  rw [key]
  exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))

private theorem quadratic_genus_bounds (hg : 0 < g) :
    4 * g ^ 2 - 1 = (2 * g - 1) * (2 * g + 1) ∧ 0 < 4 * g ^ 2 - 1 ∧ 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g + 2 - 1) * (4 * g + 3) < 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) ∧
    4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g ^ 2 - 1) * (4 * g + 2) ≤ (4 * g + 2) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hM : 4 * (k + 1) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hM, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) + 2 - 1 = 4 * k + 5 by omega]
  refine ⟨by ring, by omega, by nlinarith, by nlinarith, by ring, ?_⟩
  calc (4 * k ^ 2 + 8 * k + 3) * (4 * (k + 1) + 2) ≤ (4 * (k + 1) + 2) ^ 3 * (4 * (k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (4 * (k + 1) + 2) ^ 4 := by ring

theorem core_generation_theorem : model_lifting_existence_hypothesis := by
  intro h_arg_11697 h_mem_1570 L _ _ g C t hg h_loc_18716 ht hC
  classical
  have hS := h_arg_11697.specializes_to_endomorphism_polynomial
  have hSR := h_arg_11697.valuation_polynomial_spec
  obtain ⟨h1, h2, h3⟩ := (h_arg_11697.integral_ideal_eq g).1 L C hC
  obtain ⟨h_loc_19620, first_period_eq, hK, hlt, hsum, hMN⟩ := quadratic_genus_bounds hg
  set M := 4 * g ^ 2 - 1 with h_arg_5284
  set K := 12 * M + 1 with h_loc_10744
  set N := (4 * g + 2) ^ 4 with h_loc_22791
  have eva_108 : ∀ k : ℕ, 0 < k → k ≤ N → (k : L) ≠ 0 := by
    intro k hk h_loc_21313 h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_loc_21313
    apply h_loc_18716
    rw [small, hc, Nat.cast_mul, h0, zero_mul]
  have h_loc_4797 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      apply eva_108 (j - i) (by omega) (by omega)
      rw [Nat.cast_sub hij.le, heq, sub_self]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have h_le_7697 : 4 * g + 2 ≤ N := Nat.le_self_pow (by norm_num) _
  have h_loc_12539 : M ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMN
  have hu2 : IsUnit ((4 * g + 2 : ℕ) : L) := (eva_108 _ (by omega) h_le_7697).isUnit
  have h_loc_22544 : (2 * g).Coprime (2 * g + 1) := by simp
  have h_loc_23918 : (4 * g + 2).Coprime (4 * g + 3) := by
    rw [show 4 * g + 3 = 4 * g + 2 + 1 by ring]
    simp
  have h_loc_18144 : M.Coprime (13 * M + 1) := by simp
  have h_le_6454 : laurent_series_condition (2 * g) (C.f (2 * g)) := FinsuppSpan_2.laurent_condition_of_not_mem hC le_rfl
  have map_zeta_ratio : laurent_series_condition (2 * g + 1) (C.f (2 * g + 1)) := FinsuppSpan_2.laurent_condition_of_not_mem hC (by omega)
  have hfK : laurent_series_condition K (C.f K) := FinsuppSpan_2.laurent_condition_of_not_mem hC hK
  have h_loc_12911 : ∀ F₁, laurent_polynomial_relation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      laurent_series_condition M (t • MvPolynomial.aeval ![C.f (2 * g), C.f (2 * g + 1)] (MvPolynomial.pderiv 1 F₁)) := by
    intro F₁ hF₁
    rw [h_loc_19620]
    exact ((h_mem_1570 L _ _ _ _ (by omega) (by omega) h_loc_22544 h_le_6454 map_zeta_ratio).2 F₁ hF₁).2.1 t ht
  have h_le_8158 : ∀ (b : Fin (4 * g + 2) → L) (b' : Fin (4 * g + 3) → L) (F₂ : MvPolynomial (Fin 2) L)
      (y : L⸨X⸩), matrix_local_bound (4 * g + 2) (4 * g + 3) (C.fif_100 b) (C.fif_100 b') F₂ → laurent_series_condition M y →
      laurent_series_condition (13 * M + 1) (MvPolynomial.aeval ![C.fif_100 b, C.fif_100 b'] (MvPolynomial.pderiv 1 F₂) + y * C.f K) := by
    intro b b' F₂ y hF₂ hy
    have hm := laurent_bound_of_matrix_local_bound (by omega) hu2 (laurent_condition_of_normalized_gap_basis_1 hC (by omega) b)
      (laurent_condition_of_normalized_gap_basis_1 hC (by omega) b') hF₂
    rw [← hsum]
    refine laurent_condition_add_mul (fun n hn => ?_) hy hfK hlt
    have h0 := hm.2 n hn
    rw [HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  constructor
  swap
  · rintro ⟨b, b', d, -, -, ⟨F₁, F₂, F₃, y, hF₁, hF₂, hy, h_loc_4493, h_loc_10630⟩, hd⟩
    have h_le_5311 := laurent_condition_of_normalized_gap_basis_1 hC (by omega : 2 * g ≤ 4 * g + 2) fun h => ((b h : ℕ) : L)
    have hZ2 := laurent_condition_of_normalized_gap_basis_1 hC (by omega : 2 * g ≤ 4 * g + 3) fun h => ((b' h : ℕ) : L)
    have hR₁ := laurent_product_order_bound hS h_mem_1570 hC (by omega) (by omega) h_loc_22544 h_le_6454 map_zeta_ratio (coeff_mem_ring C _) (coeff_mem_ring C _) hF₁
    have hR₂ := laurent_product_order_bound hS h_mem_1570 hC (by omega) (by omega) h_loc_23918 h_le_5311 hZ2 (binary_eval_mem C _)
      (binary_eval_mem C _) hF₂
    have hP1 := aeval_pair_mem C.ring (coeff_mem_ring C (2 * g)) (coeff_mem_ring C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    have hW := aeval_pair_mem C.ring (binary_eval_mem C fun h => ((b h : ℕ) : L)) (binary_eval_mem C fun h => ((b' h : ℕ) : L))
      (MvPolynomial.pderiv 1 F₂)
    have h_loc_14410 : y ∈ C.ring := hy ▸ smul_mem_subalgebra _ t hP1
    have h_loc_22616 : laurent_series_condition M y := hy ▸ h_loc_12911 F₁ hF₁
    have h_le_1494 := h_le_8158 _ _ F₂ y hR₂ h_loc_22616
    have hzC := C.ring.add_mem hW (C.ring.mul_mem h_loc_14410 (coeff_mem_ring C K))
    have h_loc_19996 := laurent_product_order_bound hS h_mem_1570 hC first_period_eq (by omega) h_loc_18144 h_loc_22616 h_le_1494 h_loc_14410 hzC h_loc_4493
    have h_loc_20913 := hSR L g M (13 * M + 1) C ⟨y, h_loc_14410⟩ ⟨_, hzC⟩ F₃ hC first_period_eq (by omega) h_loc_18144 h_loc_22616 h_le_1494 h_loc_19996
    refine h1.2 fun χ => ?_
    by_cases h_loc_5658 : χ ⟨y, h_loc_14410⟩ = 0
    · refine prime_ideal_of_principal_kernel hSR hC (by omega) (by omega) h_loc_23918 (y := ⟨_, binary_eval_mem C _⟩)
        (z := ⟨_, binary_eval_mem C _⟩) h_le_5311 hZ2 hR₂ χ ?_
      rw [← map_bivariate_aeval_1 C.ring χ (binary_eval_mem C _) (binary_eval_mem C _)]
      intro h0
      apply hd
      rw [h_loc_10630]
      refine h_loc_20913.1.2 ⟨χ, h_loc_5658, ?_⟩
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + ⟨y, h_loc_14410⟩ * ⟨C.f K, coeff_mem_ring C K⟩ := rfl
      rw [this, map_add, map_mul, h0, h_loc_5658, zero_mul, add_zero]
    · refine prime_ideal_of_principal_kernel hSR hC (by omega) (by omega) h_loc_22544 (y := ⟨_, coeff_mem_ring C _⟩)
        (z := ⟨_, coeff_mem_ring C _⟩) h_le_6454 map_zeta_ratio hR₁ χ ?_
      rw [← map_bivariate_aeval_1 C.ring χ (coeff_mem_ring C _) (coeff_mem_ring C _)]
      intro h0
      apply h_loc_5658
      have : (⟨y, h_loc_14410⟩ : C.ring) = algebraMap L C.ring t * ⟨_, hP1⟩ :=
        Subtype.ext (by
          change y = ((algebraMap L C.ring t * ⟨_, hP1⟩ : C.ring) : L⸨X⸩)
          rw [hy, Genus_1.laurent_series_smul_eq_mul]
          rfl)
      rw [this, map_mul, AlgHom.commutes, h0, mul_zero]
  · intro h_le_1228
    obtain ⟨F₁, hR₁⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) h_loc_22544 h_le_6454 map_zeta_ratio).2.2.2 g C inferInstance hC
      (coeff_mem_ring C _) (coeff_mem_ring C _)
    have hP1 := aeval_pair_mem C.ring (coeff_mem_ring C (2 * g)) (coeff_mem_ring C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    set yr : C.ring := ⟨_, smul_mem_subalgebra _ t hP1⟩ with hyr
    have h_loc_22616 : laurent_series_condition M yr.1 := h_loc_12911 F₁ (polynomial_bound_of_matrix_local_bound hR₁)
    obtain ⟨hy1, hy2⟩ := laurent_ne_zero_and_order h_loc_22616
    have hQ := h3 M yr (fun h => hy1 (congrArg Subtype.val h)) hy2
    have h_finite_9 : {χ : C.ring →ₐ[L] L | χ yr = 0}.Finite := Set.finite_of_encard_le_coe hQ
    set Z := h_finite_9.toFinset with h_arg_7554
    have hZc : Z.card ≤ M := by
      rw [h_finite_9.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    choose y₀ hy₀ exists_det_difference_representation using h1.1 h_le_1228
    have he : ∀ (χ : C.ring →ₐ[L] L) j,
        pair_component C j - algebraMap L C.ring (χ (pair_component C j)) ∈ RingHom.ker χ := fun χ j => by
      simp [RingHom.mem_ker]
    choose c hc using fun χ j => exists_scalar_mod_ker_sq χ (hy₀ χ) (exists_det_difference_representation χ) (he χ j)
    have hc0 : ∀ χ, ∃ j ≤ 4 * g + 1, c χ j ≠ 0 := by
      intro χ
      by_contra! szp_100
      apply h2 χ
      refine (ker_le_span_centered_components hC χ).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have := hc χ j
      rw [szp_100 j (by omega), map_zero, zero_mul, sub_zero] at this
      exact this
    obtain ⟨τ, hτ⟩ := exists_grid_point_avoiding_hyperplanes h_loc_4797 Z (hZc.trans h_loc_12539) (fun χ => c χ (4 * g + 2))
      (fun χ (j : Fin (4 * g + 2)) => c χ j) (fun χ _ => Or.inr fun wed_100 => by
        obtain ⟨j, hj, hcj⟩ := hc0 χ
        exact hcj (congrFun wed_100 ⟨j, by omega⟩))
    set bL : Fin (4 * g + 2) → L := fun h => ((τ h : ℕ) : L) with hbL
    set h_loc_20806 : C.ring := ⟨C.fif_100 bL, binary_eval_mem C bL⟩ with h_arg_3089
    have h_loc_20148 : h_loc_20806 = pair_component C (4 * g + 2) + ∑ j, bL j • pair_component C j := binary_eval_eq_sum C bL
    have hgen : ∀ χ ∈ Z, RingHom.ker χ ≤ Ideal.span {h_loc_20806 - algebraMap L C.ring (χ h_loc_20806)} ⊔ RingHom.ker χ ^ 2 := by
      intro χ hχ
      rw [h_loc_20148]
      exact pair_component_linear_expansion χ (hy₀ χ) (exists_det_difference_representation χ) (c χ) (hc χ) bL (hτ χ hχ)
    have h_loc_18886 : laurent_series_condition (4 * g + 2) h_loc_20806.1 := laurent_condition_of_normalized_gap_basis_1 hC (by omega) bL
    have hlo_133 : ∀ χ : C.ring →ₐ[L] L, ∃ T : Finset (C.ring →ₐ[L] L), T.card ≤ 4 * g + 2 ∧
        ∀ χ' : C.ring →ₐ[L] L, χ' h_loc_20806 = χ h_loc_20806 → χ' ∈ T := by
      intro χ
      obtain ⟨hw1, exists_norm_reduction⟩ := laurent_ne_zero_and_order (laurent_condition_sub_const (by omega) h_loc_18886 (χ h_loc_20806))
      have hQ' := h3 (4 * g + 2) (h_loc_20806 - algebraMap L C.ring (χ h_loc_20806)) (fun h => hw1 (congrArg Subtype.val h)) exists_norm_reduction
      have hfin := Set.finite_of_encard_le_coe hQ'
      refine ⟨hfin.toFinset, ?_, fun χ' h => ?_⟩
      · rw [hfin.encard_eq_coe_toFinset_card] at hQ'
        exact_mod_cast hQ'
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, AlgHom.commutes, h]
        simp
    choose T hme_102 hT using hlo_133
    set P := Z.biUnion fun χ => ((T χ).erase χ).image fun χ' => (χ, χ') with h_loc_20177
    have hPc : P.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun χ _ => Finset.card_image_le.trans
        (Finset.card_erase_le.trans (hme_102 χ))).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hZc).trans hMN
    obtain ⟨τ', hτ'⟩ := exists_grid_point_avoiding_hyperplanes h_loc_4797 P hPc
      (fun p => p.2 (pair_component C (4 * g + 3)) - p.1 (pair_component C (4 * g + 3)))
      (fun p (j : Fin (4 * g + 3)) => p.2 (pair_component C j) - p.1 (pair_component C j)) (fun p hp => Or.inr fun wed_100 => by
        obtain ⟨χ, -, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hp'
        apply (Finset.mem_erase.1 hχ').1
        apply hom_ext_pair_components hC
        intro j hj
        have := congrFun wed_100 ⟨j, by omega⟩
        simpa [sub_eq_zero] using this)
    set h_loc_9794 : Fin (4 * g + 3) → L := fun h => ((τ' h : ℕ) : L) with h_arg_3317
    set h_loc_16989 : C.ring := ⟨C.fif_100 h_loc_9794, binary_eval_mem C h_loc_9794⟩ with h_le_1690
    have h_loc_25003 : laurent_series_condition (4 * g + 3) h_loc_16989.1 := laurent_condition_of_normalized_gap_basis_1 hC (by omega) h_loc_9794
    have h_loc_12479 : ∀ ψ : C.ring →ₐ[L] L,
        ψ h_loc_16989 = ψ (pair_component C (4 * g + 3)) + ∑ j : Fin (4 * g + 3), ψ (pair_component C j) * h_loc_9794 j := by
      intro ψ
      have h_loc_9520 : h_loc_16989 = pair_component C (4 * g + 3) + ∑ j, h_loc_9794 j • pair_component C j := binary_eval_eq_sum C h_loc_9794
      rw [h_loc_9520, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsep : ∀ χ ∈ Z, ∀ χ' : C.ring →ₐ[L] L, χ' h_loc_20806 = χ h_loc_20806 → χ' h_loc_16989 = χ h_loc_16989 → χ' = χ := by
      intro χ hχ χ' hy' hz'
      by_contra hne'
      have hp : (χ, χ') ∈ P := Finset.mem_biUnion.2
        ⟨χ, hχ, Finset.mem_image.2 ⟨χ', Finset.mem_erase.2 ⟨hne', hT χ χ' hy'⟩, rfl⟩⟩
      apply hτ' _ hp
      rw [h_loc_12479, h_loc_12479] at hz'
      have hs : ∑ j : Fin (4 * g + 3), (χ' (pair_component C j) - χ (pair_component C j)) * h_loc_9794 j =
          ∑ j : Fin (4 * g + 3), χ' (pair_component C j) * h_loc_9794 j - ∑ j : Fin (4 * g + 3), χ (pair_component C j) * h_loc_9794 j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      rw [hs]
      linear_combination hz'
    obtain ⟨F₂, hR₂⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) h_loc_23918 h_loc_18886 h_loc_25003).2.2.2 g C inferInstance hC
      h_loc_20806.2 h_loc_16989.2
    have hW := aeval_pair_mem C.ring h_loc_20806.2 h_loc_16989.2 (MvPolynomial.pderiv 1 F₂)
    have h_le_1494 := h_le_8158 bL h_loc_9794 F₂ yr.1 hR₂ h_loc_22616
    have hzC := C.ring.add_mem hW (C.ring.mul_mem yr.2 (coeff_mem_ring C K))
    obtain ⟨F₃, h_loc_19996⟩ := (hS.relation L _ _ _ _ first_period_eq (by omega) h_loc_18144 h_loc_22616 h_le_1494).2.2.2 g C inferInstance hC yr.2 hzC
    have h_loc_20913 := hSR L g M (13 * M + 1) C yr ⟨_, hzC⟩ F₃ hC first_period_eq (by omega) h_loc_18144 h_loc_22616 h_le_1494 h_loc_19996
    refine ⟨fun h => (τ h : ℕ), fun h => (τ' h : ℕ), F₃.coeff 0, fun h => (τ h).is_le, fun h => (τ' h).is_le,
      ⟨F₁, F₂, F₃, yr.1, polynomial_bound_of_matrix_local_bound hR₁, polynomial_bound_of_matrix_local_bound hR₂, rfl,
        polynomial_bound_of_matrix_local_bound h_loc_19996, rfl⟩, ?_⟩
    intro h0
    obtain ⟨χ, h_loc_5658, h_loc_22417⟩ := h_loc_20913.1.1 h0
    have h_mem_1515 : χ ∈ Z := by
      rw [h_arg_7554, Set.Finite.mem_toFinset]
      exact h_loc_5658
    have h_loc_22880 : χ ⟨_, hW⟩ = 0 := by
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + yr * ⟨C.f K, coeff_mem_ring C K⟩ := rfl
      rw [this, map_add, map_mul, h_loc_5658, zero_mul, add_zero] at h_loc_22417
      exact h_loc_22417
    have exi_115 : χ ⟨_, hW⟩ = MvPolynomial.eval ![χ h_loc_20806, χ h_loc_16989] (MvPolynomial.pderiv 1 F₂) :=
      map_bivariate_aeval_1 C.ring χ h_loc_20806.2 h_loc_16989.2 _
    rw [exi_115] at h_loc_22880
    exact ((hSR L g _ _ C h_loc_20806 h_loc_16989 F₂ hC (by omega) (by omega) h_loc_23918 h_loc_18886 h_loc_25003 hR₂).2 χ).2
      ⟨hsep χ h_mem_1515, hgen χ h_mem_1515⟩ h_loc_22880

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
