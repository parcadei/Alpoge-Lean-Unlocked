module
public import P.LocalParameterSubring_M43865
public import P.IntegralPolynomialEvaluation_M91485
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound.finite_place_extension_bound

open IsDedekindDomain NumberField
open scoped WithZero

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

def integral_polynomial_subring (w : HeightOneSpectrum (𝓞 L)) (g : ℕ) :
    Subring (MvPolynomial (Fin g) L) where
  carrier := {P | ∀ d, w.valuation L (P.coeff d) ≤ 1}
  mul_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_mul]
    refine Valuation.map_sum_le _ fun x _ => ?_
    rw [map_mul]; exact mul_le_one' (ha _) (hb _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (ha d) (hb d))
  zero_mem' d := by simp
  neg_mem' {a} ha d := by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact ha d

theorem mem_valuation_polynomials_iff_1 (w : HeightOneSpectrum (𝓞 L)) {P : MvPolynomial (Fin g) L} :
    P ∈ integral_polynomial_subring w g ↔ ∀ d, w.valuation L (P.coeff d) ≤ 1 := Iff.rfl

section Spread

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) {m : ℕ} (s : K) (b : Fin m → K)

theorem algebra_map_mem_local_ring {c : L} (hc : w.valuation L c ≤ 1) :
    algebraMap L K c ∈ local_parameter_subring w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))

theorem generator_mem_local_ring (i : Fin g) : u i ∈ local_parameter_subring w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem inv_mem_local_ring_1 : s⁻¹ ∈ local_parameter_subring w u s b :=
  Subring.subset_closure (Or.inl (Or.inr rfl))

theorem generator_mem_height_one_ring (k : Fin m) : b k ∈ local_parameter_subring w u s b :=
  Subring.subset_closure (Or.inr ⟨k, rfl⟩)

theorem aeval_mem_valuation_locus {P : MvPolynomial (Fin g) L} (hP : P ∈ integral_polynomial_subring w g) :
    MvPolynomial.aeval u P ∈ local_parameter_subring w u s b :=
  integral_polynomial_evaluation w u _ (fun _ hc => algebra_map_mem_local_ring w u s b hc)
    (generator_mem_local_ring w u s b) P hP

theorem inv_aeval_mem_of_product (S T : MvPolynomial (Fin g) L) (hT : T ∈ integral_polynomial_subring w g)
    (adj_101 : MvPolynomial.aeval u T ≠ 0) :
    (MvPolynomial.aeval u S)⁻¹ ∈ local_parameter_subring w u (MvPolynomial.aeval u (S * T)) b := by
  have e : (MvPolynomial.aeval u S)⁻¹ =
      (MvPolynomial.aeval u (S * T))⁻¹ * MvPolynomial.aeval u T := by
    rw [map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101, mul_one]
  rw [e]
  exact mul_mem (inv_mem_local_ring_1 w u _ b) (aeval_mem_valuation_locus w u _ b hT)

end Spread

section Fraction

def represents_fraction (A : Subring K) (x : K) : Prop := ∃ r ∈ A, ∃ s ∈ A, s ≠ 0 ∧ x * s = r

variable {A : Subring K}

theorem represents_fraction.weight_parity_of_finite_steps {x : K} (hx : x ∈ A) : represents_fraction A x :=
  ⟨x, hx, 1, one_mem _, one_ne_zero, mul_one x⟩

theorem represents_fraction.add {x y : K} (hx : represents_fraction A x) (hy : represents_fraction A y) :
    represents_fraction A (x + y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_1215, uniform_points_of_torsion_orbit_sum⟩ := hy
  refine ⟨r * s' + r' * s, add_mem (mul_mem hr hs') (mul_mem hr' hs), s * s', mul_mem hs hs',
    mul_ne_zero hs0 h_ne_zero_1215, ?_⟩
  rw [← hxs, ← uniform_points_of_torsion_orbit_sum]; ring

theorem represents_fraction.mul {x y : K} (hx : represents_fraction A x) (hy : represents_fraction A y) :
    represents_fraction A (x * y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_1215, uniform_points_of_torsion_orbit_sum⟩ := hy
  refine ⟨r * r', mul_mem hr hr', s * s', mul_mem hs hs', mul_ne_zero hs0 h_ne_zero_1215, ?_⟩
  rw [← hxs, ← uniform_points_of_torsion_orbit_sum]; ring

theorem represents_fraction.exi_104 {x : K} (hx : represents_fraction A x) : represents_fraction A x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [inv_zero]; exact represents_fraction.weight_parity_of_finite_steps (zero_mem _)
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  have hr0 : r ≠ 0 := by rw [← hxs]; exact mul_ne_zero hx0 hs0
  refine ⟨s, hs, r, hr, hr0, ?_⟩
  rw [← hxs]; field_simp

theorem represents_fraction.pol_100 {ι : Type} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, represents_fraction A (f i)) :
    represents_fraction A (∑ i ∈ t, f i) :=
  Finset.sum_induction f (represents_fraction A) (fun _ _ => represents_fraction.add)
    (represents_fraction.weight_parity_of_finite_steps (zero_mem _)) hf

end Fraction

section Primitive

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (O : ValuationSubring K)

theorem aeval_ne_zero_of_unit_coeff (hu : AlgebraicIndependent L u) {P : MvPolynomial (Fin g) L}
    (hP1 : ∃ d, w.valuation L (P.coeff d) = 1) : MvPolynomial.aeval u P ≠ 0 := by
  intro h
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.mp hu (by rw [h, map_zero])
  obtain ⟨d, hd⟩ := hP1
  simp [hP0] at hd

theorem valuation_extension_aeval (hO : valuation_extension_data_1 w u O)
    (h_mem_1949 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) {P : MvPolynomial (Fin g) L}
    (hP : P ∈ integral_polynomial_subring w g) (hP0 : MvPolynomial.aeval u P ≠ 0)
    (hinv : (MvPolynomial.aeval u P)⁻¹ ∈ O) : ∃ d, w.valuation L (P.coeff d) = 1 := by
  by_contra eva_108
  push_neg at eva_108
  have hQ : MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) ∈ O := by
    rw [hO]; intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, hπ]
    have hle := le_exp_neg_one_of_lt_one_2 (lt_of_le_of_ne (hP d) (eva_108 d))
    calc (WithZero.exp (-1 : ℤ))⁻¹ * w.valuation L (P.coeff d)
        ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := mul_le_mul_right hle _
      _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
  have hmem : (algebraMap L K π)⁻¹ ∈ O := by
    have e : (algebraMap L K π)⁻¹ = MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) *
        (MvPolynomial.aeval u P)⁻¹ := by
      rw [map_mul, MvPolynomial.aeval_C, map_inv₀, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
    rw [e]; exact mul_mem hQ hinv
  rw [← map_inv₀, h_mem_1949, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem valuation_extension_of_power_mem (hO : valuation_extension_data_1 w u O)
    (h_mem_1949 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {P Q : MvPolynomial (Fin g) L}
    (hP : P ∈ integral_polynomial_subring w g) (hP1 : ∃ d, w.valuation L (P.coeff d) = 1)
    (hQ : Q ∈ integral_polynomial_subring w g) (h_loc_3705 : ∃ d, w.valuation L (Q.coeff d) = 1) :
    ∃ d, w.valuation L ((P * Q).coeff d) = 1 := by
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_loc_19231 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine valuation_extension_aeval w u O hO h_mem_1949 hπ (mul_mem hP hQ) ?_ ?_
  · rw [map_mul]
    exact mul_ne_zero (aeval_ne_zero_of_unit_coeff w u hu hP1) (aeval_ne_zero_of_unit_coeff w u hu h_loc_3705)
  · rw [map_mul, mul_inv]
    exact mul_mem (rank_one_valuation_extension u w π O hO uniformizer_ne_zero_1 h_loc_19231 hrank P hP hP1)
      (rank_one_valuation_extension u w π O hO uniformizer_ne_zero_1 h_loc_19231 hrank Q hQ h_loc_3705)

theorem valuation_extension_of_rank_one_1 (hO : valuation_extension_data_1 w u O)
    (h_mem_1949 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin g) L)
    (hf : ∀ i ∈ t, f i ∈ integral_polynomial_subring w g ∧ ∃ d, w.valuation L ((f i).coeff d) = 1) :
    (∏ i ∈ t, f i) ∈ integral_polynomial_subring w g ∧
      ∃ d, w.valuation L ((∏ i ∈ t, f i).coeff d) = 1 :=
  Finset.prod_induction f
    (fun P => P ∈ integral_polynomial_subring w g ∧ ∃ d, w.valuation L (P.coeff d) = 1)
    (fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      valuation_extension_of_power_mem w u O hO h_mem_1949 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩)
    ⟨one_mem _, ⟨0, by simp⟩⟩ hf

theorem exists_primitive_valuation_polynomial (hO : valuation_extension_data_1 w u O) (hu : AlgebraicIndependent L u)
    {y : K} (hy : y ∈ IntermediateField.adjoin L (Set.range u)) (h_mem_1530 : y ∈ O) :
    ∃ S p : MvPolynomial (Fin g) L, S ∈ integral_polynomial_subring w g ∧
      (∃ d, w.valuation L (S.coeff d) = 1) ∧ p ∈ integral_polynomial_subring w g ∧
      y * MvPolynomial.aeval u S = MvPolynomial.aeval u p := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) L) a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have finite_family_of_valuation_bound : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  obtain ⟨c, s₀, hc, rfl, hs₀, hs₁⟩ := exists_normalized_polynomial_1 w s hs0
  have h_le_8713 : algebraMap L K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [map_mul, MvPolynomial.aeval_C] at finite_family_of_valuation_bound hy'
  have h_ne_zero_703 : MvPolynomial.aeval u s₀ ≠ 0 := right_ne_zero_of_mul finite_family_of_valuation_bound
  have he : y * MvPolynomial.aeval u s₀ = MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) := by
    rw [hy', map_mul, MvPolynomial.aeval_C, map_inv₀]; field_simp
  refine ⟨s₀, _, hs₀, hs₁, ?_, he⟩
  have hmem : MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) ∈ O := by
    rw [← he]; exact mul_mem h_mem_1530 ((hO s₀).2 hs₀)
  exact (hO _).1 hmem

theorem valuation_extension_of_rank_one (hO : valuation_extension_data_1 w u O)
    (h_mem_1949 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) (f : Polynomial K) (hf : f.Monic)
    (hfc : ∀ i, f.coeff i ∈ IntermediateField.adjoin L (Set.range u) ∧ f.coeff i ∈ O) {x : K}
    (hx : f.eval x = 0) :
    ∃ (S : MvPolynomial (Fin g) L) (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ integral_polynomial_subring w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧
      P.Monic ∧ (∀ i, P.coeff i ∈ integral_polynomial_subring w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * x) = 0 := by
  classical
  set n := f.natDegree
  choose s p hs hs1 hp he using fun i : Fin n =>
    exists_primitive_valuation_polynomial w u O hO hu (hfc i).1 (hfc i).2
  obtain ⟨hS, hS1⟩ := valuation_extension_of_rank_one_1 w u O hO h_mem_1949 hπ hrank hu Finset.univ s
    (fun i _ => ⟨hs i, hs1 i⟩)
  let Q : Fin n → MvPolynomial (Fin g) L :=
    fun i => p i * (∏ j ∈ Finset.univ.erase i, s j) * (∏ j, s j) ^ (n - i - 1)
  have hQ : ∀ i, Q i ∈ integral_polynomial_subring w g := fun i =>
    mul_mem (mul_mem (hp i) (prod_mem fun j _ => hs j)) (pow_mem hS _)
  have hQe : ∀ i : Fin n,
      MvPolynomial.aeval u (Q i) = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
    intro i
    have hi := i.2
    have hni : n - (i : ℕ) = (n - i - 1) + 1 := by omega
    have h_ne_zero_788 : MvPolynomial.aeval u (∏ j, s j) =
        MvPolynomial.aeval u (s i) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j) := by
      rw [map_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.aeval u (s j))
        (Finset.mem_univ i)).symm
    calc MvPolynomial.aeval u (Q i)
        = MvPolynomial.aeval u (p i) * (∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by
          simp only [Q, map_mul, map_pow, map_prod]
      _ = f.coeff i * (MvPolynomial.aeval u (s i) *
            ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by rw [← he i]; ring
      _ = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
          rw [← h_ne_zero_788]; conv_rhs => rw [hni, pow_succ]
          ring
  let T := integral_polynomial_subring w g
  let P₁ : Polynomial T :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (⟨Q i, hQ i⟩ : T) * Polynomial.X ^ (i : ℕ)
  have hP₁ : P₁.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  refine ⟨∏ j, s j, P₁.map T.subtype, hS, hS1, hP₁.map _, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (P₁.coeff i).2
  have hfx : f.eval x = x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul, add_comm,
      Fin.sum_univ_eq_sum_range (fun i => f.coeff i * x ^ i)]
  rw [Polynomial.map_map, Polynomial.eval_map]
  simp only [P₁, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hc : ∀ i : Fin n, ((MvPolynomial.aeval u).toRingHom.comp T.subtype) ⟨Q i, hQ i⟩ =
      MvPolynomial.aeval u (Q i) := fun i => rfl
  simp only [hc, hQe]
  generalize MvPolynomial.aeval u (∏ j, s j) = σ
  calc (σ * x) ^ n + ∑ i : Fin n, f.coeff i * σ ^ (n - i) * (σ * x) ^ (i : ℕ)
      = σ ^ n * (x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ)) := by
        rw [mul_add, Finset.mul_sum, mul_pow]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : σ ^ n = σ ^ (n - i) * σ ^ (i : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel i.2.le]
        rw [h, mul_pow]; ring
    _ = 0 := by rw [← hfx, hx, mul_zero]

end Primitive

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound.finite_place_extension_bound
