module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial w_arith.V.EffectiveForm_1
open scoped Pointwise

variable {L : Type} [Field L]

private noncomputable instance : DecidableEq (PowerSeries L) := Classical.decEq _

private def power_series_order_condition (n : ℕ) (f : PowerSeries L) : Prop :=
  ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe_1 W n ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom f = 0

private lemma power_series_order_condition.mono {n n' : ℕ} {f : PowerSeries L} (h : power_series_order_condition n f) (hn : n ≤ n') :
    power_series_order_condition n' f := by
  obtain ⟨W, hW, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨W, hW, ⟨h1.trans hn, fun i => (h2 i).trans hn⟩, h3⟩

private def induced_coordinate_submodule (T : Finset (PowerSeries L)) (D : ℕ) : Submodule L (PowerSeries L) :=
  Submodule.span L ((Finset.image (fun p : ℕ × PowerSeries L => PowerSeries.X ^ p.1 * p.2)
    (Finset.range (D + 1) ×ˢ T) : Finset (PowerSeries L)) : Set (PowerSeries L))

private lemma pow_mul_mem_coordinate_submodule {T : Finset (PowerSeries L)} {D D' : ℕ} (i : ℕ) (hD : D + i ≤ D')
    {y : PowerSeries L} (hy : y ∈ induced_coordinate_submodule T D) : PowerSeries.X ^ i * y ∈ induced_coordinate_submodule T D' := by
  unfold induced_coordinate_submodule at *
  induction hy using Submodule.span_induction with
  | mem z hz =>
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range] at hz
    obtain ⟨⟨k, t⟩, ⟨hk, ht⟩, rfl⟩ := hz
    apply Submodule.subset_span
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(i + k, t), ⟨by omega, ht⟩, by simp [pow_add, mul_assoc]⟩
  | zero => simp
  | add a b _ _ ha hb => simpa only [mul_add] using add_mem ha hb
  | smul a b _ hb => simpa only [mul_smul_comm] using Submodule.smul_mem _ a hb

private lemma coordinate_submodule_complexity {T : Finset (PowerSeries L)} {D : ℕ} {δ x : PowerSeries L}
    (hδ : δ ≠ 0) (h : ∀ j ≤ T.card, δ * x ^ j ∈ induced_coordinate_submodule T D) :
    power_series_order_condition (T.card * D + T.card) x := by
  set M := T.card
  set N := M * D
  set v : Fin (N + 1) × Fin (M + 1) → PowerSeries L :=
    fun p => δ * (PowerSeries.X ^ (p.1 : ℕ) * x ^ (p.2 : ℕ))
  have hmem (p : Fin (N + 1) × Fin (M + 1)) : v p ∈ induced_coordinate_submodule T (N + D) := by
    have := p.1.2
    simpa only [v, mul_left_comm] using pow_mul_mem_coordinate_submodule (D' := N + D) (p.1 : ℕ) (by omega)
      (h p.2 (Nat.lt_succ_iff.mp p.2.2))
  have h_linIndep_60 : ¬ LinearIndependent L v := by
    intro hli
    have : FiniteDimensional L (induced_coordinate_submodule T (N + D)) := by
      unfold induced_coordinate_submodule
      exact FiniteDimensional.span_finset L _
    have hc := (LinearIndependent.of_comp (induced_coordinate_submodule T (N + D)).subtype
      (v := fun p => (⟨v p, hmem p⟩ : induced_coordinate_submodule T (N + D))) hli).fintype_card_le_finrank
    have hr : Module.finrank L (induced_coordinate_submodule T (N + D)) ≤ (N + D + 1) * M :=
      (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp [M]))
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    have : (N + D + 1) * M < (N + 1) * (M + 1) := by
      simp only [N]
      nlinarith
    omega
  obtain ⟨c, hc, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_60
  refine ⟨∑ p, C (C (c p) * X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ), fun hW => hp₀ ?_, ⟨?_, fun j => ?_⟩, ?_⟩
  · have h0 := congrArg (fun W : L[X][X] => (W.coeff (p₀.2 : ℕ)).coeff (p₀.1 : ℕ)) hW
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h0
    rw [Finset.sum_eq_single p₀ (fun p _ hp => ?_) (by simp)] at h0
    · simpa using h0
    split_ifs with h2
    · rw [coeff_C_mul_X_pow, ite_eq_right_iff]
      exact fun h1 => absurd (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)) hp
    · exact coeff_zero _
  · refine natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact (Nat.lt_succ_iff.mp p.2.2).trans (Nat.le_add_left _ _)
  · rw [finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      exact (Nat.lt_succ_iff.mp p.1.2).trans (Nat.le_add_right _ _)
    · simp
  · have hsum : δ * ∑ p, c p • (PowerSeries.X ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) = 0 := by
      rw [Finset.mul_sum]
      simpa only [v, mul_smul_comm] using hc
    rw [← (mul_eq_zero.mp hsum).resolve_left hδ, eval₂_finsetSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, coeToPowerSeries.ringHom_apply]
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.smul_eq_C_mul, mul_assoc]

private lemma mul_mem_induced_coordinate_submodule {T T' : Finset (PowerSeries L)} {D D' : ℕ} {y z : PowerSeries L}
    (hy : y ∈ induced_coordinate_submodule T D) (hz : z ∈ induced_coordinate_submodule T' D') : y * z ∈ induced_coordinate_submodule (T * T') (D + D') := by
  have hyz : y * z ∈ induced_coordinate_submodule T D * induced_coordinate_submodule T' D' := Submodule.mul_mem_mul hy hz
  unfold induced_coordinate_submodule at hyz ⊢
  rw [Submodule.span_mul_span] at hyz
  refine Submodule.span_mono ?_ hyz
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range] at ha hb ⊢
  obtain ⟨⟨i, t⟩, ⟨hi, ht⟩, rfl⟩ := ha
  obtain ⟨⟨j, t'⟩, ⟨hj, ht'⟩, rfl⟩ := hb
  refine ⟨⟨i + j, t * t'⟩, ⟨by omega, Finset.mul_mem_mul ht ht'⟩, ?_⟩
  simp only
  ring

private lemma polynomial_mul_mem_coordinate_submodule {T : Finset (PowerSeries L)} {D : ℕ} {p : L[X]} {t : PowerSeries L}
    (hp : p.natDegree ≤ D) (ht : t ∈ T) : (p : PowerSeries L) * t ∈ induced_coordinate_submodule T D := by
  rw [p.as_sum_range' (D + 1) (by omega)]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hmem : PowerSeries.X ^ i * t ∈ induced_coordinate_submodule T D :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i, t⟩,
      Finset.mem_product.mpr ⟨hi, ht⟩, rfl⟩))
  have heq : ((C (p.coeff i) * X ^ i : L[X]) : PowerSeries L) * t =
      p.coeff i • (PowerSeries.X ^ i * t) := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.smul_eq_C_mul]
    ring
  rw [Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.C_mul_X_pow_eq_monomial, heq]
  exact Submodule.smul_mem _ _ hmem
private lemma filtered_polynomial_aux {K : Type} [CommRing K] [Algebra L K] (F : ℕ → Submodule L K)
    (bounded_field_representation_one : (1 : K) ∈ F 0) (hmul : ∀ i j x y, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    {v y : K} {d : ℕ} (hd : 0 < d) (c : ℕ → K) (wed_100 : v ∈ F 1) (hc : ∀ r, c r ∈ F 1)
    (hrel : v * y ^ d = ∑ r ∈ Finset.range d, c r * y ^ r) :
    ∀ J m, m ≤ J → ∃ c' : ℕ → K, (∀ r, c' r ∈ F J) ∧
      v ^ J * y ^ m = ∑ r ∈ Finset.range d, c' r * y ^ r := by
  have ten_101 : ∀ k, v ^ k ∈ F k := fun k => by
    induction k with
    | zero => simpa using bounded_field_representation_one
    | succ k ih => rw [pow_succ]; exact hmul k 1 _ _ ih wed_100
  have h_loc_18716 : ∀ J m, m < d → ∃ c' : ℕ → K, (∀ r, c' r ∈ F J) ∧
      v ^ J * y ^ m = ∑ r ∈ Finset.range d, c' r * y ^ r := fun J m h_le_3771 =>
    ⟨fun r => if r = m then v ^ J else 0, fun r => by
      dsimp only; split_ifs; exacts [ten_101 J, zero_mem _],
      by simp [ite_mul, Finset.sum_ite_eq', h_le_3771]⟩
  intro J
  induction J with
  | zero => exact fun m hm => h_loc_18716 0 m (by omega)
  | succ J ih =>
    intro m hm
    by_cases h_le_3771 : m < d
    · exact h_loc_18716 _ m h_le_3771
    obtain ⟨k, rfl⟩ : ∃ k, m = k + d := ⟨m - d, by omega⟩
    choose C hC hE using fun r => ih (k + min r (d - 1)) (by omega)
    refine ⟨fun s => ∑ r ∈ Finset.range d, c r * C r s,
      fun s => Submodule.sum_mem _ fun r _ => ?_, ?_⟩
    · rw [add_comm J 1]
      exact hmul 1 J _ _ (hc r) (hC r s)
    calc v ^ (J + 1) * y ^ (k + d)
        = ∑ r ∈ Finset.range d, c r * (v ^ J * y ^ (k + min r (d - 1))) := by
          rw [show v ^ (J + 1) * y ^ (k + d) = v ^ J * y ^ k * (v * y ^ d) by ring, hrel,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have := Finset.mem_range.1 hr
          rw [min_eq_left (by omega), pow_add]
          ring
      _ = _ := by
          simp_rw [hE, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]

private def power_series_family (a : PowerSeries L) (g : ℕ) : Finset (PowerSeries L) :=
  (Finset.range (g + 1)).image (a ^ ·)

private lemma pow_mem_generated_submodule {g : ℕ} {a : PowerSeries L} (h : power_series_order_condition g a) :
    ∃ ℓ : L[X], ℓ ≠ 0 ∧ ∀ e m, m ≤ e →
      (ℓ : PowerSeries L) ^ e * a ^ m ∈ induced_coordinate_submodule (power_series_family a g) (g * e) := by
  obtain ⟨W, hW, ⟨hd, hc⟩, exi_115⟩ := h
  have has_matrix_derivative_at_ratio : 0 < W.natDegree := Nat.pos_of_ne_zero fun h0 => hW <| by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_eq_zero_iff] at exi_115
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, exi_115, map_zero]
  have hz : ∀ {T : Finset (PowerSeries L)} {t}, t ∈ T → t ∈ induced_coordinate_submodule T 0 := fun ht =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(0, _), Finset.mem_product.2 ⟨by simp, ht⟩, by simp⟩))
  have bounded_field_representation_one : (1 : PowerSeries L) ∈ induced_coordinate_submodule {1} (g * 0) := by
    simpa using hz (Finset.mem_singleton_self (1 : PowerSeries L))
  have hmul : ∀ i j (x y : PowerSeries L), x ∈ induced_coordinate_submodule {1} (g * i) → y ∈ induced_coordinate_submodule {1} (g * j) →
      x * y ∈ induced_coordinate_submodule {1} (g * (i + j)) := fun i j x y hx hy => by
    simpa [mul_add] using mul_mem_induced_coordinate_submodule hx hy
  have hcoe : ∀ p : L[X], p.natDegree ≤ g → (p : PowerSeries L) ∈ induced_coordinate_submodule {1} (g * 1) :=
    fun p hp => by simpa using polynomial_mul_mem_coordinate_submodule hp (Finset.mem_singleton_self (1 : PowerSeries L))
  have hrel : (W.leadingCoeff : PowerSeries L) * a ^ W.natDegree =
      ∑ r ∈ Finset.range W.natDegree, (-(W.coeff r : PowerSeries L)) * a ^ r := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at exi_115
    simp only [Polynomial.coeToPowerSeries.ringHom_apply] at exi_115
    simp only [neg_mul, Finset.sum_neg_distrib, Polynomial.leadingCoeff]
    linear_combination exi_115
  refine ⟨W.leadingCoeff, leadingCoeff_ne_zero.mpr hW, fun e m hm => ?_⟩
  obtain ⟨c', hc', heq⟩ := filtered_polynomial_aux (fun i => induced_coordinate_submodule {1} (g * i)) bounded_field_representation_one hmul has_matrix_derivative_at_ratio
    (fun r => -(W.coeff r : PowerSeries L)) (hcoe _ (hc _)) (fun r => neg_mem (hcoe _ (hc r)))
    hrel e m hm
  rw [heq]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hr' : a ^ r ∈ power_series_family a g := Finset.mem_image.mpr
    ⟨r, Finset.mem_range.mpr (by have := Finset.mem_range.1 hr; omega), rfl⟩
  have h1 := mul_mem_induced_coordinate_submodule (hc' r) (hz hr')
  rwa [add_zero, Finset.singleton_mul, one_smul] at h1
private def auxiliary_degree_cutoff (n g e : ℕ) : ℕ :=
  ((g + 1) ^ n * (e + 1)) ^ 2 * (n * g * e) + (g + 1) ^ n * (e + 1)

private lemma prod_mem_coordinate_submodule {ι : Type} (s : Finset ι) (T : ι → Finset (PowerSeries L)) (D : ι → ℕ)
    (y : ι → PowerSeries L) (h : ∀ k ∈ s, y k ∈ induced_coordinate_submodule (T k) (D k)) :
    ∏ k ∈ s, y k ∈ induced_coordinate_submodule (∏ k ∈ s, T k) (∑ k ∈ s, D k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(0, 1), by simp, by simp⟩))
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    exact mul_mem_induced_coordinate_submodule (h k (Finset.mem_insert_self k s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma card_prod_finset_le {ι : Type} (s : Finset ι) (T : ι → Finset (PowerSeries L)) :
    (∏ k ∈ s, T k).card ≤ ∏ k ∈ s, (T k).card :=
  Finset.le_prod_of_submultiplicative Finset.card Finset.card_one.le (fun _ _ => Finset.card_mul_le)
    s T

private def power_series_span {n : ℕ} (a : Fin n → PowerSeries L) (E : ℕ) : Submodule L (PowerSeries L) :=
  (MvPolynomial.restrictTotalDegree (Fin n) L E).map (MvPolynomial.aeval a).toLinearMap

private lemma mem_series_span_iff {n : ℕ} {a : Fin n → PowerSeries L} {E : ℕ} {x : PowerSeries L} :
    x ∈ power_series_span a E ↔
      ∃ Q, MvPolynomial.totalDegree (R := L) Q ≤ E ∧ MvPolynomial.aeval a Q = x := by
  simp only [power_series_span, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]
  rfl

private lemma mv_eval_coordinate_bound {n g : ℕ} (a : Fin n → PowerSeries L) (ℓ : Fin n → L[X])
    (hℓ : ∀ k e m, m ≤ e → (ℓ k : PowerSeries L) ^ e * a k ^ m ∈ induced_coordinate_submodule (power_series_family (a k) g) (g * e))
    (E : ℕ) (Q : MvPolynomial (Fin n) L) (hQ : Q.totalDegree ≤ E) :
    (∏ k, (ℓ k : PowerSeries L) ^ E) * MvPolynomial.aeval a Q ∈
      induced_coordinate_submodule (∏ k, power_series_family (a k) g) (n * (g * E)) := by
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, 
    mul_left_comm (∏ k, (ℓ k : PowerSeries L) ^ E), ← Finset.prod_mul_distrib, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    prod_mem_coordinate_submodule Finset.univ (fun k => power_series_family (a k) g) (fun _ => g * E) _ fun k _ =>
      hℓ k E (s k) ((MvPolynomial.monomial_le_degreeOf k hs).trans
        ((MvPolynomial.degreeOf_le_totalDegree Q k).trans hQ))

private lemma nonzero_polynomial_specialization {n g e : ℕ} (a : Fin n → PowerSeries L)
    (ha : ∀ i, power_series_order_condition g (a i)) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L)
    (h_loc_999 : W.natDegree ≤ e) (h_cont_42 : ∀ j, (W.coeff j).totalDegree ≤ e)
    (eva_108 : W.map (MvPolynomial.aeval (R := L) a).toRingHom ≠ 0)
    (hf : W.eval₂ (MvPolynomial.aeval (R := L) a).toRingHom f = 0) :
    power_series_order_condition (auxiliary_degree_cutoff n g e) f := by
  set V := W.map (MvPolynomial.aeval (R := L) a).toRingHom with hV
  have h_loc_1837 : V.eval f = 0 := by rw [hV, Polynomial.eval_map]; exact hf
  have h_diff_65 : V.natDegree ≤ e := Polynomial.natDegree_map_le.trans h_loc_999
  have wed_100 : V.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 eva_108
  have hd : 0 < V.natDegree := Nat.pos_of_ne_zero fun h0 => wed_100 (by
    rwa [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C, ← h0] at h_loc_1837)
  have hrel : V.leadingCoeff * f ^ V.natDegree =
      ∑ r ∈ Finset.range V.natDegree, (-V.coeff r) * f ^ r := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h_loc_1837
    simp only [neg_mul, Finset.sum_neg_distrib, Polynomial.leadingCoeff]
    linear_combination h_loc_1837
  have hcoeff : ∀ r, V.coeff r ∈ power_series_span a (e * 1) := fun r =>
    mem_series_span_iff.2 ⟨W.coeff r, by simpa using h_cont_42 r, by rw [hV, Polynomial.coeff_map]; rfl⟩
  have hmul : ∀ i j x y, x ∈ power_series_span a (e * i) → y ∈ power_series_span a (e * j) →
      x * y ∈ power_series_span a (e * (i + j)) := by
    intro i j x y hx hy
    obtain ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, rfl⟩⟩ := And.intro (mem_series_span_iff.1 hx) (mem_series_span_iff.1 hy)
    exact mem_series_span_iff.2 ⟨P * Q, (P.totalDegree_mul Q).trans (by linarith), map_mul ..⟩
  have red := filtered_polynomial_aux (fun J => power_series_span a (e * J)) (mem_series_span_iff.2 ⟨1, by simp, map_one _⟩)
    hmul hd (fun r => -V.coeff r) (hcoeff _) (fun r => neg_mem (hcoeff r)) hrel
  choose ℓ h_ne_zero_134 hℓ using fun k => pow_mem_generated_submodule (ha k)
  set T := (∏ k, power_series_family (a k) g) * power_series_family f e
  set M := T.card
  have hδ : (∏ k, (ℓ k : PowerSeries L) ^ (e * M)) * V.leadingCoeff ^ M ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _
      (by rw [Ne, Polynomial.coe_eq_zero_iff]; exact h_ne_zero_134 k)) (pow_ne_zero _ wed_100)
  have key : ∀ j ≤ M, (∏ k, (ℓ k : PowerSeries L) ^ (e * M)) * V.leadingCoeff ^ M * f ^ j ∈
      induced_coordinate_submodule T (n * (g * (e * M))) := fun j hj => by
    obtain ⟨c', hc', h_loc_5482⟩ := red M j hj
    rw [mul_assoc, Polynomial.leadingCoeff, h_loc_5482, Finset.mul_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨Q, hQ, one_sub_commutes_ad⟩ := mem_series_span_iff.1 (hc' r)
    have h1 := one_sub_commutes_ad ▸ mv_eval_coordinate_bound a ℓ hℓ (e * M) Q hQ
    have h2 : f ^ r ∈ induced_coordinate_submodule (power_series_family f e) 0 := Submodule.subset_span <| Finset.mem_coe.2 <|
      Finset.mem_image.2 ⟨(0, f ^ r), Finset.mem_product.2 ⟨by simp, Finset.mem_image_of_mem _
        (Finset.mem_range.2 (by have := Finset.mem_range.1 hr; omega))⟩, by simp⟩
    simpa only [mul_assoc, Nat.add_zero] using mul_mem_induced_coordinate_submodule h1 h2
  refine (coordinate_submodule_complexity hδ key).mono ?_
  have hc : ∀ (b : PowerSeries L) m, (power_series_family b m).card ≤ m + 1 :=
    fun b m => Finset.card_image_le.trans (Finset.card_range _).le
  have adm_100 : M ≤ (g + 1) ^ n * (e + 1) := Finset.card_mul_le.trans (Nat.mul_le_mul
    ((card_prod_finset_le _ _).trans ((Finset.prod_le_pow_card _ _ _ fun k _ => hc _ _).trans (by simp)))
    (hc f e))
  rw [show M * (n * (g * (e * M))) = M ^ 2 * (n * g * e) by ring, auxiliary_degree_cutoff]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left adm_100 2)) adm_100
private lemma eq_zero_of_pow_dvd_series {g : ℕ} {p : L[X]} (hp : p.natDegree ≤ g)
    (hX : PowerSeries.X ^ (g + 1) ∣ (p : PowerSeries L)) : p = 0 := by
  rw [PowerSeries.X_pow_dvd_iff] at hX
  ext i
  by_cases hi : i < g + 1
  · simpa [coeff_coe] using hX i hi
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).trans (coeff_zero i).symm

private lemma coeff_eq_zero_of_dvd_sum {g : ℕ} {f : PowerSeries L} (h : power_series_order_condition g f)
    (hX : PowerSeries.X ^ (g + 1) ∣ f) : f = 0 := by
  obtain ⟨W, hW, ⟨-, hc⟩, hf⟩ := h
  by_contra eq_zero_of_rat_mul_integral
  obtain ⟨Q, hQ⟩ : X ^ W.natTrailingDegree ∣ W :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have tan_101 : Q.coeff 0 = W.coeff W.natTrailingDegree := by
    rw [← coeff_X_pow_mul Q W.natTrailingDegree 0, zero_add, ← hQ]
  have hk : W.coeff W.natTrailingDegree ≠ 0 := mt trailingCoeff_eq_zero.1 hW
  rw [hQ, eval₂_mul, eval₂_X_pow] at hf
  have hQf := (mul_eq_zero.1 hf).resolve_left (pow_ne_zero _ eq_zero_of_rat_mul_integral)
  rw [← divX_mul_X_add Q, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
    coeToPowerSeries.ringHom_apply] at hQf
  exact hk (tan_101 ▸ eq_zero_of_pow_dvd_series (tan_101 ▸ hc _) (by
    rw [eq_neg_of_add_eq_zero_right hQf]; exact (hX.mul_left _).neg_right))

private def lift_bivariate_polynomial_1 (W : L[X][X]) : MvPolynomial (Fin 2) L :=
  W.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private lemma eval_complexified_bivariate_polynomial (W : L[X][X]) (f : PowerSeries L) :
    MvPolynomial.aeval ![PowerSeries.X, f] (lift_bivariate_polynomial_1 W) = W.eval₂ coeToPowerSeries.ringHom f := by
  have h := hom_eval₂ W (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval (R := L) ![PowerSeries.X, f]).toRingHom (MvPolynomial.X 1)
  have hφ : (MvPolynomial.aeval (R := L) ![PowerSeries.X, f]).toRingHom.comp
      (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) = coeToPowerSeries.ringHom := by
    ext c <;> simp [coeToPowerSeries.ringHom_apply, coe_C, coe_X]
  rw [hφ] at h
  simpa [lift_bivariate_polynomial_1] using h

private lemma total_degree_bivariate_le {W : L[X][X]} {n₁ n₂ : ℕ} (hd : W.natDegree ≤ n₁)
    (hc : ∀ j, (W.coeff j).natDegree ≤ n₂) : (lift_bivariate_polynomial_1 W).totalDegree ≤ n₂ + n₁ := by
  have hτ : ∀ p : L[X], p.natDegree ≤ n₂ →
      (eval₂RingHom (MvPolynomial.C (σ := Fin 2)) (MvPolynomial.X 0) p).totalDegree ≤ n₂ := by
    intro p hp
    rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp)]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [lift_bivariate_polynomial_1, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.add_le_add (hτ _ (hc j)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

private lemma eval_coefficient_derivative (W : L[X][X]) (f : PowerSeries L) {N : ℕ}
    (hN : W.natDegree ≤ N + 1) :
    PowerSeries.derivative (W.eval₂ coeToPowerSeries.ringHom f) =
      (∑ j ∈ Finset.range (N + 2), C (derivative (W.coeff j)) * X ^ j).eval₂
        coeToPowerSeries.ringHom f +
      (derivative W).eval₂ coeToPowerSeries.ringHom f * PowerSeries.derivative f := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), eval₂_eq_sum_range' _
    ((natDegree_derivative_le W).trans_lt (by omega : W.natDegree - 1 < N + 1)), eval₂_finsetSum,
    map_sum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    coeToPowerSeries.ringHom_apply, PowerSeries.derivative_coe, coeff_derivative, smul_eq_mul,
    nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((j : L[X]) : PowerSeries L) = j := map_natCast (coeToPowerSeries.ringHom (R := L)) j
    push_cast
    rw [hj]
    ring

private lemma series_variable_complexity : power_series_order_condition 1 (PowerSeries.X : PowerSeries L) := by
  refine ⟨X - C X, X_sub_C_ne_zero _, ⟨?_, fun j => ?_⟩, ?_⟩
  · rw [natDegree_X_sub_C]
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> refine (natDegree_sub_le _ _).trans ?_ <;> simp
  · simp [coeToPowerSeries.ringHom_apply, coe_X]

variable [CharZero L]

private lemma derivative_complexity_bound {g : ℕ} {f : PowerSeries L} (h : power_series_order_condition g f) :
    power_series_order_condition (auxiliary_degree_cutoff 2 (g + 1) (2 * g + 1)) (PowerSeries.derivative f) := by
  classical
  have hex : ∃ k, ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe_1 W g ∧
      W.eval₂ coeToPowerSeries.ringHom f = 0 ∧ W.natDegree = k := by
    obtain ⟨W, h1, h2, h3⟩ := h; exact ⟨_, W, h1, h2, h3, rfl⟩
  obtain ⟨W, h_ne_zero_699, h_loc_999, h_loc_18103, h_le_2487⟩ := Nat.find_spec hex
  have exists_weighted_homogeneous_monic_relation : W.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C, coeToPowerSeries.ringHom_apply,
      coe_eq_zero_iff] at h_loc_18103
    exact h_ne_zero_699 (by rw [eq_C_of_natDegree_eq_zero h0, h_loc_18103, map_zero])
  have h_loc_9210 : DegreeLe_1 (derivative W) g := by
    refine ⟨(natDegree_derivative_le W).trans ((Nat.sub_le _ _).trans h_loc_999.1), fun j => ?_⟩
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact h_loc_999.2 _
  have h_ne_zero_1287 : (derivative W).eval₂ coeToPowerSeries.ringHom f ≠ 0 := fun h0 => by
    have := Nat.find_min' hex ⟨_, derivative_ne_zero.2 exists_weighted_homogeneous_monic_relation, h_loc_9210, h0, rfl⟩
    exact absurd (h_le_2487 ▸ this) (not_le.2 (natDegree_derivative_lt exists_weighted_homogeneous_monic_relation))
  have local_valuation_transfer_of_variable_family := eval_coefficient_derivative W f (N := g) (h_loc_999.1.trans (Nat.le_succ g))
  rw [h_loc_18103, map_zero] at local_valuation_transfer_of_variable_family
  set DifferentialHeightData : L[X][X] := ∑ j ∈ Finset.range (g + 2), C (derivative (W.coeff j)) * X ^ j with h_loc_11380
  have h_le_3057 : DifferentialHeightData.natDegree ≤ g + 1 := natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le j).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have h_le_7384 : ∀ j, (DifferentialHeightData.coeff j).natDegree ≤ g := fun j => by
    rw [h_loc_11380, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq]
    split_ifs
    · exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h_loc_999.2 j))
    · simp
  refine nonzero_polynomial_specialization ![PowerSeries.X, f] ?_
    (C (lift_bivariate_polynomial_1 (derivative W)) * X + C (lift_bivariate_polynomial_1 DifferentialHeightData)) _ ?_ ?_ ?_ ?_
  · exact Fin.forall_fin_two.2 ⟨series_variable_complexity.mono (by omega), h.mono (by omega)⟩
  · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_X_le.trans (by omega))) (by rw [natDegree_C]; omega))
  · intro j
    have h1 := total_degree_bivariate_le h_loc_9210.1 h_loc_9210.2
    have h2 := total_degree_bivariate_le h_le_3057 h_le_7384
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs <;> simp <;> omega
  · intro h0
    have h1 := congrArg (fun p => coeff p 1) h0
    simp only [coeff_map, coeff_add, coeff_C_mul_X, coeff_C, ite_true, one_ne_zero, ite_false,
      add_zero, coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    exact h_ne_zero_1287 (by rw [← eval_complexified_bivariate_polynomial]; exact h1)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      eval_complexified_bivariate_polynomial]
    rw [local_valuation_transfer_of_variable_family]
    ring
omit [CharZero L] in
private lemma self_pow_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

omit [CharZero L] in
private lemma le_window_of_le_pow {G G' : ℕ → ℕ} (hG : Lift G G') {g B : ℕ} (hx : 4 ≤ G g)
    (hB : B ≤ G g ^ 18) : B ≤ G' g := by
  have hy : G g ^ 6 ≤ G (G g) := ((Nat.pow_le_pow_right (by omega) (by omega)).trans
    (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _)).trans (hG.1.2 (G g))
  have h_le_1393 : 4 ≤ G (G g) := le_trans (by nlinarith [Nat.pow_le_pow_left hx 6]) hy
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc B ≤ (G g ^ 6) ^ 3 := by rw [← pow_mul]; exact hB
    _ ≤ G (G g) ^ 3 := Nat.pow_le_pow_left hy 3
    _ ≤ G (G g) ^ G (G g) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[3] g := self_pow_le_window      hG.1 _
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num) g
    _ ≤ G' g := hG.2 g

omit [CharZero L] in
private lemma recursive_weight_estimate_1 {x P N : ℕ} (hx : 2 ≤ x) (hP : P ≤ x ^ 4) (hN : N ≤ x ^ 4) :
    P ^ 2 * N + P ≤ x ^ 18 :=
  calc P ^ 2 * N + P ≤ (x ^ 4) ^ 2 * x ^ 4 + x ^ 12 :=
        add_le_add (by gcongr) (hP.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
    _ = 2 * x ^ 12 := by ring
    _ ≤ x * x ^ 12 := Nat.mul_le_mul_right _ hx
    _ = x ^ 13 := by ring
    _ ≤ x ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)

omit [CharZero L] in
private lemma lifted_degree_bounds {G G' : ℕ → ℕ} (hG : Lift G G') {n g : ℕ} (hn : n ≤ g) :
    auxiliary_degree_cutoff n g g ≤ G' g ∧ auxiliary_degree_cutoff 2 (g + 1) (2 * g + 1) ≤ G' g := by
  have hk : (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
  have hgx : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans hk
  have h4 : 4 ≤ (g + 2) ^ 2 := by nlinarith
  have hx : 4 ≤ G g := h4.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
  have hsq : G g ≤ G g ^ 2 := Nat.le_self_pow (by omega) _
  refine ⟨le_window_of_le_pow hG hx (recursive_weight_estimate_1 (by omega) ?_ ?_),
    le_window_of_le_pow hG hx (recursive_weight_estimate_1 (by omega) ?_ ?_)⟩
  · calc (g + 1) ^ n * (g + 1) = (g + 1) ^ (n + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G g ^ 4 := hk.trans (Nat.le_self_pow (by omega) _)
  · calc n * g * g ≤ G g * G g * G g := by gcongr <;> omega
      _ = G g ^ 3 := by ring
      _ ≤ G g ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · calc (g + 1 + 1) ^ 2 * (2 * g + 1 + 1) ≤ G g ^ 2 * (G g * G g) := by gcongr; nlinarith
      _ = G g ^ 4 := by ring
  · calc 2 * (g + 1) * (2 * g + 1) ≤ G g * G g * (G g * G g) := by gcongr <;> nlinarith
      _ = G g ^ 4 := by ring

theorem power_series_field_property : relative_trace_condition_2 := by
  intro G G' hG L _ _ g
  refine ⟨fun f hf hX => coeff_eq_zero_of_dvd_sum hf hX, fun f hf => (derivative_complexity_bound hf).mono
    (lifted_degree_bounds hG le_rfl).2, fun n a W f hn ha h_loc_999 h_cont_42 eva_108 hf =>
    (nonzero_polynomial_specialization a ha W f h_loc_999 h_cont_42 eva_108 hf).mono (lifted_degree_bounds hG hn).1⟩

end Corollaries_1.Curves_1
