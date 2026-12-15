import Mathlib

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

variable {φ O : Type} [CommRing O]

def weighted_polynomial_submodule_transform (u : φ → ℕ) (g : ℕ) (Z : Submodule O (MvPolynomial φ (Polynomial O))) (y : ℕ) :
    Submodule O (MvPolynomial φ (Polynomial O)) :=
  ⨆ (β : φ →₀ ℕ) (e : ℕ) (_ : weight u β + e * g ≤ y), Submodule.span O {monomial β 1} * Z ^ e

variable (u : φ → ℕ) (g : ℕ) (Z : Submodule O (MvPolynomial φ (Polynomial O)))

private theorem monomial_span_mul_pow_le {β : φ →₀ ℕ} {e y : ℕ}
    (h : weight u β + e * g ≤ y) :
    Submodule.span O {monomial β 1} * Z ^ e ≤ weighted_polynomial_submodule_transform u g Z y :=
  le_iSup₂_of_le (f := fun (β : φ →₀ ℕ) (e : ℕ) =>
    ⨆ (_ : weight u β + e * g ≤ y), Submodule.span O {monomial β 1} * Z ^ e) β e
        (le_iSup_of_le h le_rfl)

private theorem weighted_transform_le {M : Submodule O (MvPolynomial φ (Polynomial O))} {y : ℕ}
    (h : ∀ (β : φ →₀ ℕ) (e : ℕ), weight u β + e * g ≤ y →
        Submodule.span O {monomial β 1} * Z ^ e ≤ M) :
    weighted_polynomial_submodule_transform u g Z y ≤ M :=
  iSup₂_le fun β e => iSup_le (h β e)

private theorem monomial_mem_weighted_transform {β : φ →₀ ℕ} {y : ℕ} (h : weight u β ≤ y) :
    (monomial β 1 : MvPolynomial φ (Polynomial O)) ∈ weighted_polynomial_submodule_transform u g Z y :=
  monomial_span_mul_pow_le u g Z (e := 0) (by simpa using h)
    (by rw [pow_zero, mul_one]; exact Submodule.mem_span_singleton_self _)

private theorem one_mem_weighted_transform_zero :
    (1 : MvPolynomial φ (Polynomial O)) ∈ weighted_polynomial_submodule_transform u g Z 0 :=
  monomial_mem_weighted_transform u g Z (β := 0) (by simp)

theorem weighted_transform_mono {y y' : ℕ} (h : y ≤ y') : weighted_polynomial_submodule_transform u g Z y ≤
    weighted_polynomial_submodule_transform u g Z y' :=
  weighted_transform_le u g Z fun _ _ hβ => monomial_span_mul_pow_le u g Z (hβ.trans h)

theorem weighted_transform_supermultiplicative (y y' : ℕ) :
    weighted_polynomial_submodule_transform u g Z y * weighted_polynomial_submodule_transform u g Z y' ≤ weighted_polynomial_submodule_transform u g Z (y + y') := by
  simp only [weighted_polynomial_submodule_transform, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun β' e' => iSup_le fun h' => iSup₂_le fun β e => iSup_le fun h => ?_
  have hm : (monomial (β + β') 1 : MvPolynomial φ (Polynomial O)) =
      monomial β 1 * monomial β' 1 := by
    rw [monomial_mul_monomial, one_mul]
  calc Submodule.span O {monomial β 1} * Z ^ e * (Submodule.span O {monomial β' 1} * Z ^ e')
      = Submodule.span O {monomial (β + β') 1} * Z ^ (e + e') := by
        rw [hm, ← Set.singleton_mul_singleton, ← Submodule.span_mul_span, pow_add]; ring
    _ ≤ _ := monomial_span_mul_pow_le u g Z (by rw [map_add, add_mul]; omega)

theorem le_weighted_transform : Z ≤ weighted_polynomial_submodule_transform u g Z g := by
  have h := monomial_span_mul_pow_le u g Z (β := 0) (e := 1) (y := g) (by simp)
  rwa [← one_def, ← Submodule.one_eq_span, one_mul, pow_one] at h

theorem map_const_mem_weighted_transform {p : MvPolynomial φ O} {y : ℕ}
    (hp : ∀ β ∈ p.support, weight u β ≤ y) :
    MvPolynomial.map Polynomial.C p ∈ weighted_polynomial_submodule_transform u g Z y := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  rw [map_monomial, show (monomial β (Polynomial.C (p.coeff β)) : MvPolynomial φ (Polynomial O)) =
      p.coeff β • monomial β 1 by rw [smul_monomial, Polynomial.smul_eq_C_mul, mul_one]]
  exact Submodule.smul_mem _ _ (monomial_mem_weighted_transform u g Z (hp β hβ))

private theorem weighted_transform_le_ideal_sup (I : Ideal (MvPolynomial φ (Polynomial O))) (y y' : ℕ) :
    (I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z y) * weighted_polynomial_submodule_transform u g Z y' ≤
      I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z (y + y') := by
  rw [Submodule.sup_mul]
  exact sup_le_sup (Submodule.mul_le.2 fun _ hm _ _ => I.mul_mem_right _ hm)
      (weighted_transform_supermultiplicative u g Z y y')

private theorem pow_le_weighted_transform {W : Submodule O (MvPolynomial φ (Polynomial O))}
    (hW : W ≤ weighted_polynomial_submodule_transform u g Z g) (k : ℕ) : W ^ k ≤ weighted_polynomial_submodule_transform u g Z (k * g) := by
  induction k with
  | zero => simpa [Submodule.one_le] using one_mem_weighted_transform_zero u g Z
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (mul_le_mul' ih hW).trans (weighted_transform_supermultiplicative u g Z _ _)

private theorem prod_pow_mem_submodule_pow_1 {ι A : Type*} [CommSemiring A] [Algebra O A] (M : Submodule O A)
    (t : Finset ι) (x : ι → A) (k : ι → ℕ) (hx : ∀ i ∈ t, x i ∈ M) :
    ∏ i ∈ t, x i ^ k i ∈ M ^ ∑ i ∈ t, k i := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Submodule.one_le.mp (le_refl (1 : Submodule O A))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hx i (Finset.mem_insert_self i t)) _)
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

private theorem unit_monomial_eq_variable_product [Fintype φ] (k : φ →₀ ℕ) :
    (monomial k 1 : MvPolynomial φ (Polynomial O)) = ∏ v, X v ^ k v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

private theorem wei_101 [Fintype φ] (β : φ →₀ ℕ) : weight u β = ∑ v, β v * u v := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [smul_eq_mul]

private theorem span_pow_succ_le_weighted [Fintype φ] (a : φ → ℕ) (s : ℕ)
    (I : Ideal (MvPolynomial φ (Polynomial O))) (hg : 0 < g) (ha : ∀ v, a v * u v = g)
    (hs : (Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
        Z) ^ (s + 1) ≤
      I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z ((s + 1) * g - 1))
    {β : φ →₀ ℕ} {e : ℕ} (hy : s * g + ∑ v, (a v - 1) * u v < weight u β + e * g) :
    Submodule.span O {monomial β 1} * Z ^ e ≤
      I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z (weight u β + e * g - 1) := by
  classical
  set W := Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
      Z with hW
  have h_lt_942 : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h => by
    have := ha v
    rw [h, zero_mul] at this
    omega
  set q : φ → ℕ := fun v => β v / a v with hq
  set β₀ : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => β v % a v with hβ₀
  have h_loc_8408 : ∀ v, β₀ v = β v % a v := fun v => rfl
  have hw : weight u β = weight u β₀ + (∑ v, q v) * g := by
    rw [wei_101, wei_101, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h_loc_8408, ← ha v]
    conv_lhs => rw [← Nat.mod_add_div (β v) (a v)]
    ring
  have hw₀ : weight u β₀ ≤ ∑ v, (a v - 1) * u v := by
    rw [wei_101]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ ?_
    rw [h_loc_8408]
    have := Nat.mod_lt (β v) (h_lt_942 v)
    omega
  have hmono : (monomial β 1 : MvPolynomial φ (Polynomial O)) =
      monomial β₀ 1 * ∏ v, (X v ^ a v) ^ q v := by
    rw [unit_monomial_eq_variable_product, unit_monomial_eq_variable_product, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, ← pow_add, h_loc_8408, Nat.mod_add_div]
  set c := ∑ v, q v + e with hc
  have hcs : s + 1 ≤ c := by
    have h1 : c * g = (∑ v, q v) * g + e * g := add_mul _ _ _
    have h2 : s * g < c * g := by rw [hw] at hy; omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have h_le_1248 : W ≤ weighted_polynomial_submodule_transform u g Z g := by
    refine sup_le ((Submodule.span_le).2 ?_) (le_weighted_transform u g Z)
    rintro _ ⟨v, rfl⟩
    show X v ^ a v ∈ weighted_polynomial_submodule_transform u g Z g
    rw [X_pow_eq_monomial]
    exact monomial_mem_weighted_transform u g Z (β := Finsupp.single v (a v))
        (by simp [weight_apply, ha v])
  have hP : (∏ v, (X v ^ a v) ^ q v : MvPolynomial φ (Polynomial O)) ∈ W ^ ∑ v, q v :=
    prod_pow_mem_submodule_pow_1 W _ _ _ fun v _ => Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have h_loc_3890 : Submodule.span O {(monomial β₀ 1 : MvPolynomial φ (Polynomial O))} ≤
      weighted_polynomial_submodule_transform u g Z (weight u β₀) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (monomial_mem_weighted_transform u g Z le_rfl)
  have h_loc_9726 : weight u β₀ + ((s + 1) * g - 1 + (c - (s + 1)) * g) ≤ weight u β + e * g - 1 := by
    have h1 : (s + 1) * g + (c - (s + 1)) * g = (∑ v, q v) * g + e * g := by
      rw [← add_mul, Nat.add_sub_cancel' hcs, hc, add_mul]
    have h2 : g ≤ (s + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    rw [hw]
    omega
  calc Submodule.span O {monomial β 1} * Z ^ e
      ≤ Submodule.span O {monomial β₀ 1} * W ^ (∑ v, q v) * W ^ e := by
        rw [hmono, ← Set.singleton_mul_singleton, ← Submodule.span_mul_span]
        exact mul_le_mul' (mul_le_mul' le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 hP))
          (pow_le_pow_left' le_sup_right e)
    _ = Submodule.span O {monomial β₀ 1} * (W ^ (s + 1) * W ^ (c - (s + 1))) := by
        rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_cancel' hcs]
    _ ≤ weighted_polynomial_submodule_transform u g Z (weight u β₀) * (I.restrictScalars O ⊔
          weighted_polynomial_submodule_transform u g Z ((s + 1) * g - 1 + (c - (s + 1)) * g)) :=
        mul_le_mul' h_loc_3890 ((mul_le_mul' hs (pow_le_weighted_transform u g Z h_le_1248 _)).trans
          (weighted_transform_le_ideal_sup u g Z I _ _))
    _ ≤ I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z (weight u β + e * g - 1) := by
        rw [mul_comm]
        exact (weighted_transform_le_ideal_sup u g Z I _ _).trans
          (sup_le_sup_left (weighted_transform_mono u g Z (by omega)) _)

private theorem span_pow_succ_le_ideal [Fintype φ] (a : φ → ℕ) (s : ℕ)
    (I : Ideal (MvPolynomial φ (Polynomial O))) (hg : 0 < g) (ha : ∀ v, a v * u v = g)
    (hs : (Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
        Z) ^ (s + 1) ≤
      I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z ((s + 1) * g - 1)) (y : ℕ) :
    weighted_polynomial_submodule_transform u g Z y ≤
      I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z (s * g + ∑ v, (a v - 1) * u v) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases hy : y ≤ s * g + ∑ v, (a v - 1) * u v
    · exact (weighted_transform_mono u g Z hy).trans le_sup_right
    · have hy1 : weighted_polynomial_submodule_transform u g Z y ≤ I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z (y - 1) := by
        refine weighted_transform_le u g Z fun β e h => ?_
        rcases h.lt_or_eq with h | h
        · exact (monomial_span_mul_pow_le u g Z (Nat.le_sub_one_of_lt h)).trans le_sup_right
        · have := span_pow_succ_le_weighted u g Z a s I hg ha hs (β := β) (e := e) (by omega)
          rwa [h] at this
      exact hy1.trans (sup_le le_sup_left (ih (y - 1) (by omega)))

private theorem exists_mem_weighted_transform
    (hz : ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial O)) ∈ weighted_polynomial_submodule_transform u g Z y)
    (r : MvPolynomial φ (Polynomial O)) : ∃ y, r ∈ weighted_polynomial_submodule_transform u g Z y := by
  have log_height_add_le_of_finrank_le : ∀ {r r' : MvPolynomial φ (Polynomial O)}, (∃ y, r ∈ weighted_polynomial_submodule_transform u g Z y) →
      (∃ y, r' ∈ weighted_polynomial_submodule_transform u g Z y) → ∃ y, r + r' ∈ weighted_polynomial_submodule_transform u g Z y :=
    fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', add_mem
        (weighted_transform_mono u g Z (Nat.le_add_right y y') hy)
      (weighted_transform_mono u g Z (Nat.le_add_left y' y) hy')⟩
  have hmul : ∀ {r r' : MvPolynomial φ (Polynomial O)}, (∃ y, r ∈ weighted_polynomial_submodule_transform u g Z y) →
      (∃ y, r' ∈ weighted_polynomial_submodule_transform u g Z y) → ∃ y, r * r' ∈ weighted_polynomial_submodule_transform u g Z y :=
    fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', weighted_transform_supermultiplicative u g Z y y' (Submodule.mul_mem_mul hy hy')⟩
  induction r using MvPolynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on with
    | C c =>
      refine ⟨0, ?_⟩
      rw [show (C (Polynomial.C c) : MvPolynomial φ (Polynomial O)) = c • 1 by
        rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]]
      exact Submodule.smul_mem _ _ (one_mem_weighted_transform_zero u g Z)
    | add f f' hf hf' => rw [C_add]; exact log_height_add_le_of_finrank_le hf hf'
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, C_mul]
      exact hmul ih hz
  | add r r' hr hr' => exact log_height_add_le_of_finrank_le hr hr'
  | mul_X r v hr =>
    refine hmul hr ⟨u v, ?_⟩
    exact monomial_mem_weighted_transform u g Z (β := Finsupp.single v 1) (by simp [weight_apply])

private theorem weighted_transform_le_span_pow [Fintype φ] (hu : ∀ v, 0 < u v) (hg : 0 < g) (y : ℕ) :
    weighted_polynomial_submodule_transform u g Z y ≤
      (Submodule.span O (insert 1 (Set.range X)) ⊔ Z :
          Submodule O (MvPolynomial φ (Polynomial O))) ^ y := by
  classical
  set V := (Submodule.span O (insert 1 (Set.range X)) ⊔ Z :
      Submodule O (MvPolynomial φ (Polynomial O)))
  have h1 : (1 : Submodule O (MvPolynomial φ (Polynomial O))) ≤ V :=
    Submodule.one_le.mpr (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _)))
  refine weighted_transform_le u g Z fun β e h => ?_
  have hX : (monomial β 1 : MvPolynomial φ (Polynomial O)) ∈ V ^ ∑ v, β v := by
    rw [unit_monomial_eq_variable_product]
    exact prod_pow_mem_submodule_pow_1 V _ _ _ fun v _ =>
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩))
  have exists_weighted_homogeneous_monic_relation : ∑ v, β v + e ≤ y := by
    have h2 : ∑ v, β v ≤ weight u β := by
      rw [wei_101]
      exact Finset.sum_le_sum fun v _ => Nat.le_mul_of_pos_right _ (hu v)
    have h3 : e ≤ e * g := Nat.le_mul_of_pos_right _ hg
    omega
  calc Submodule.span O {monomial β 1} * Z ^ e ≤ V ^ (∑ v, β v) * V ^ e :=
        mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 hX)
            (pow_le_pow_left' le_sup_right e)
    _ = V ^ (∑ v, β v + e) := (pow_add _ _ _).symm
    _ ≤ V ^ y := pow_le_pow_right' h1 exists_weighted_homogeneous_monic_relation

theorem weighted_generator_power_bound [Fintype φ] (a : φ → ℕ) (s : ℕ)
    (I : Ideal (MvPolynomial φ (Polynomial O))) (hg : 0 < g) (ha : ∀ v, a v * u v = g) (int_109 : Z.FG)
    (hs : (Submodule.span O (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial O))) ⊔
        Z) ^ (s + 1) ≤
      I.restrictScalars O ⊔ weighted_polynomial_submodule_transform u g Z ((s + 1) * g - 1))
    (hz : ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial O)) ∈ weighted_polynomial_submodule_transform u g Z y) :
    ∃ p : Polynomial O, p.Monic ∧ (C p : MvPolynomial φ (Polynomial O)) ∈ I := by
  classical
  have hu : ∀ v, 0 < u v := fun v => Nat.pos_of_ne_zero fun h => by
    have := ha v
    rw [h, mul_zero] at this
    omega
  set N := s * g + ∑ v, (a v - 1) * u v
  set V := (Submodule.span O (insert 1 (Set.range X)) ⊔ Z :
      Submodule O (MvPolynomial φ (Polynomial O)))
  have hV : (V ^ N).FG := ((Submodule.fg_span ((Set.finite_range _).insert 1)).sup int_109).pow N
  have htop : (V ^ N).map (Ideal.Quotient.mkₐ O I).toLinearMap = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective O I x
    obtain ⟨y, hy⟩ := exists_mem_weighted_transform u g Z hz r
    obtain ⟨i, hi, f, hf, rfl⟩ := Submodule.mem_sup.1
        (span_pow_succ_le_ideal u g Z a s I hg ha hs y hy)
    refine ⟨f, weighted_transform_le_span_pow u g Z hu hg N hf, ?_⟩
    have hi' : Ideal.Quotient.mk I i = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hi
    simp [Ideal.Quotient.mkₐ_eq_mk, hi']
  have : Module.Finite O (MvPolynomial φ (Polynomial O) ⧸ I) := ⟨htop ▸ hV.map _⟩
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := IsIntegral.of_finite O (Ideal.Quotient.mkₐ O I (C Polynomial.X))
  refine ⟨p, projection_intertwines_matrix, ?_⟩
  have h_loc_5678 : Polynomial.aeval (C Polynomial.X : MvPolynomial φ (Polynomial O)) p = C p := by
    change Polynomial.aeval (algebraMap (Polynomial O)
        (MvPolynomial φ (Polynomial O)) Polynomial.X) p =
      algebraMap (Polynomial O) (MvPolynomial φ (Polynomial O)) p
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, h_loc_5678, Ideal.Quotient.mkₐ_eq_mk] at hp
  exact Ideal.Quotient.eq_zero_iff_mem.1 hp

end w_arith.MultivariatePolynomialCoefficients
