import P.SumDerivationsApplyEqSum_M93562

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section LocalRing

variable {Y : ProjectiveImageCriterion k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)}

private theorem mul_not_mem_prime_of_not_mem {s t : Y.exists_chart_for_parameter_fiber b} (hs : s ∉ q.asIdeal) (ht : t ∉ q.asIdeal) :
    s * t ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim hs ht

private theorem local_ring_mul_mem {y w : K} (hy : y ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    y * w ∈ Y.localRing_1 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, hlo_166⟩ := hw
  refine ⟨s * t, mul_not_mem_prime_of_not_mem hs ht, ?_⟩
  have e : ((s * t : Y.exists_chart_for_parameter_fiber b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact mul_mem hsy hlo_166

private theorem local_ring_add_mem {y w : K} (hy : y ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    y + w ∈ Y.localRing_1 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, hlo_166⟩ := hw
  refine ⟨s * t, mul_not_mem_prime_of_not_mem hs ht, ?_⟩
  have e : ((s * t : Y.exists_chart_for_parameter_fiber b) : K) * (y + w) =
      (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact add_mem (mul_mem t.2 hsy) (mul_mem s.2 hlo_166)

private theorem neg_mem_local_ring {y : K} (hy : y ∈ Y.localRing_1 b q) : -y ∈ Y.localRing_1 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨s, hs, by rw [mul_neg]; exact neg_mem hsy⟩

variable (Y b q) in
private def valuation_subring_as_subring : Subring K where
  carrier := Y.localRing_1 b q
  mul_mem' := local_ring_mul_mem
  one_mem' := mem_local_ring_of_mem_chart Y b q (one_mem _)
  add_mem' := local_ring_add_mem
  zero_mem' := mem_local_ring_of_mem_chart Y b q (zero_mem _)
  neg_mem' := neg_mem_local_ring

private theorem mem_valuation_iff_local_ring {y : K} : y ∈ valuation_subring_as_subring Y b q ↔ y ∈ Y.localRing_1 b q := Iff.rfl

private theorem sub_mem_local_ring {y w : K} (hy : y ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    y - w ∈ Y.localRing_1 b q := by
  rw [sub_eq_add_neg]; exact local_ring_add_mem hy (neg_mem_local_ring hw)

private theorem exists_common_local_denominator {ι : Type} [Finite ι] (y : ι → K)
    (hy : ∀ i, y i ∈ Y.localRing_1 b q) :
    ∃ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal ∧ ∀ i, (t : K) * y i ∈ Y.exists_chart_for_parameter_fiber b := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hsy using hy
  refine ⟨∏ i, s i, fun h => ?_, fun i => ?_⟩
  · exact (q.asIdeal.primeCompl.prod_mem fun i _ => hs i) h
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have e : (((∏ j ∈ Finset.univ.erase i, s j) * s i : Y.exists_chart_for_parameter_fiber b) : K) * y i =
        ((∏ j ∈ Finset.univ.erase i, s j : Y.exists_chart_for_parameter_fiber b) : K) * ((s i : K) * y i) := by
      rw [MulMemClass.coe_mul]; ring
    rw [e]
    exact mul_mem (Subtype.prop _) (hsy i)

private theorem derivation_mem_local_ring_1 (E : Derivation k K K) (hE : ∀ y ∈ Y.exists_chart_for_parameter_fiber b, E y ∈ Y.exists_chart_for_parameter_fiber b)
    {y : K} (hy : y ∈ Y.localRing_1 b q) : E y ∈ Y.localRing_1 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨s * s, mul_not_mem_prime_of_not_mem hs hs, ?_⟩
  have e : ((s * s : Y.exists_chart_for_parameter_fiber b) : K) * E y =
      (s : K) * E ((s : K) * y) - E (s : K) * ((s : K) * y) := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (hE _ hsy)) (mul_mem (hE _ s.2) hsy)

private theorem derivation_preserves_chart (E : Derivation k K K)
    (hE : ∀ i, E (Y.x i / Y.x b) ∈ Y.exists_chart_for_parameter_fiber b) : ∀ y ∈ Y.exists_chart_for_parameter_fiber b, E y ∈ Y.exists_chart_for_parameter_fiber b := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hE i
  | algebraMap r => rw [E.map_algebraMap]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | mul x w hx' hw' hx hw =>
    have hx'' : x ∈ Y.exists_chart_for_parameter_fiber b := hx'
    have hw'' : w ∈ Y.exists_chart_for_parameter_fiber b := hw'
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx'' hw) (mul_mem hw'' hx)

private theorem exists_chart_preserving_derivation {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {w : polynomial_data_5 k K} :
    w ∈ chart_submodule_1 Y b J ↔ (∀ y ∈ Y.exists_chart_for_parameter_fiber b, w.1 y ∈ Y.exists_chart_for_parameter_fiber b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.exists_chart_for_parameter_fiber b := Iff.rfl

end LocalRing

private theorem derivation_prod_pow {ι : Type} (E : Derivation k K K) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (a : ι → ℕ) (S : Finset ι) :
    E (∏ i ∈ S, z i ^ a i) = (∑ i ∈ S, (a i : K) * (E (z i) / z i)) * ∏ i ∈ S, z i ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, E.leibniz, ih, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have h_loc_114 := hz j
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · simp only [h, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, mul_zero, add_zero]
    · obtain ⟨r, hr⟩ : ∃ r, a j = r + 1 := ⟨a j - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

variable [CharZero k] {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

omit [CharZero k] in
private theorem coordinate_mul_deriv_monomial (hz : ∀ i, z i ≠ 0) (D : Derivation k K K) (m : Fin n)
    (hD : ∀ i, D (z i) = if i = m then 1 else 0) :
    indexed_monomial_value z a m * D (∏ i, z i ^ a i) = (a m : K) * ∏ i, z i ^ a i := by
  rw [derivation_prod_pow D hz a, ← mul_assoc]
  congr 1
  simp only [hD, ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold indexed_monomial_value
  split_ifs with h
  · field_simp [hz m]
  · have h0 : a m = 0 := by omega
    simp [h0]

omit [CharZero k] in
private theorem indexed_monomial_mem_local_ring (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l) (m : Fin n) :
    indexed_monomial_value z a m ∈ Y.localRing_1 b q := by
  unfold indexed_monomial_value
  split_ifs
  · exact (hloc.1 m).1
  · exact mem_local_ring_of_mem_chart Y b q (one_mem _)

omit [CharZero k] in
private theorem projective_chart_value_ne_zero (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l) :
    projective_chart_value Y₀ g d b₀ l ≠ 0 :=
  div_ne_zero hloc.2.2.1 (pow_ne_zero _ (Y₀.x_ne b₀))

omit [CharZero k] in
private theorem prod_pow_ne_zero_1 (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l) :
    ∏ i, z i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hloc.1 i).2.1

omit [CharZero k] in
private theorem scaled_deriv_chart_value (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l)
    (D : Derivation k K K) (m : Fin n) (hD : ∀ i, D (z i) = if i = m then 1 else 0)
    (derivation_mem_2 : ∀ w ∈ Y.localRing_1 b q, D w ∈ Y.localRing_1 b q) (l' : Fin s) :
    indexed_monomial_value z a m * D (projective_chart_value Y₀ g d b₀ l') / projective_chart_value Y₀ g d b₀ l ∈ Y.localRing_1 b q := by
  have eq_zero_of_rat_mul_integral := projective_chart_value_ne_zero hloc
  have hπ := prod_pow_ne_zero_1 hloc
  have h_loc_9478 := coordinate_mul_deriv_monomial (a := a) (fun i => (hloc.1 i).2.1) D m hD
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Y.localRing_1 b q, projective_chart_value Y₀ g d b₀ l' = u * ∏ i, z i ^ a i :=
    ⟨_, hloc.2.2.2.2 l', (div_mul_cancel₀ _ hπ).symm⟩
  obtain ⟨w, hw, h_loc_19231⟩ : ∃ w ∈ Y.localRing_1 b q, ∏ i, z i ^ a i = w * projective_chart_value Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ eq_zero_of_rat_mul_integral).symm⟩
  have e : indexed_monomial_value z a m * D (projective_chart_value Y₀ g d b₀ l') / projective_chart_value Y₀ g d b₀ l =
      ((a m : K) * u + indexed_monomial_value z a m * D u) * w := by
    rw [hfu, D.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : indexed_monomial_value z a m * (u * D (∏ i, z i ^ a i) + (∏ i, z i ^ a i) * D u) =
        u * (indexed_monomial_value z a m * D (∏ i, z i ^ a i)) +
          (∏ i, z i ^ a i) * (indexed_monomial_value z a m * D u) := by
      ring
    rw [e2, h_loc_9478, h_loc_19231]
    field_simp
  rw [e]
  refine local_ring_mul_mem (local_ring_add_mem (local_ring_mul_mem ?_ hu) (local_ring_mul_mem (indexed_monomial_mem_local_ring hloc m)
    (derivation_mem_2 u hu))) hw
  exact mem_local_ring_of_mem_chart Y b q (natCast_mem _ _)

omit [CharZero k] in
private theorem div_monomial_mem_local_ring (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l) {h : K}
    (hh : h ∈ chart_polynomial_span Y₀ Y g d b₀ b) : h / ∏ i, z i ^ a i ∈ Y.localRing_1 b q := by
  have hh' : h ∈ Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range (projective_chart_value Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hloc.2.2.2.2 l'
  | zero => rw [zero_div]; exact mem_local_ring_of_mem_chart Y b q (zero_mem _)
  | add x w _ _ hx hw => rw [add_div]; exact local_ring_add_mem hx hw
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact local_ring_mul_mem (mem_local_ring_of_mem_chart Y b q r.2) hx

omit [CharZero k] in
private theorem derivation_preserves_chart_span (E : Derivation k K K) (hE : ∀ y ∈ Y.exists_chart_for_parameter_fiber b, E y ∈ Y.exists_chart_for_parameter_fiber b)
    (hgen : ∀ l', E (projective_chart_value Y₀ g d b₀ l') ∈ chart_polynomial_span Y₀ Y g d b₀ b) :
    ∀ h ∈ chart_polynomial_span Y₀ Y g d b₀ b, E h ∈ chart_polynomial_span Y₀ Y g d b₀ b := by
  intro h hh
  have hh' : h ∈ Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range (projective_chart_value Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hgen l'
  | zero => rw [map_zero]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | smul r x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    have hx'' : x ∈ chart_polynomial_span Y₀ Y g d b₀ b := hx'
    exact add_mem ((chart_polynomial_span Y₀ Y g d b₀ b).smul_mem r hx)
      ((chart_polynomial_span Y₀ Y g d b₀ b).smul_mem ⟨E r, hE r r.2⟩ hx'')

private theorem log_deriv_coordinate_mem (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l) (E : Derivation k K K)
    (hlo_107 : ∀ y ∈ Y.exists_chart_for_parameter_fiber b, E y ∈ Y.exists_chart_for_parameter_fiber b)
    (h_le_6873 : ∀ h ∈ chart_polynomial_span Y₀ Y g d b₀ b, E h ∈ chart_polynomial_span Y₀ Y g d b₀ b) (m : Fin n)
    (ham : 0 < a m) : E (z m) / z m ∈ Y.localRing_1 b q := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i => (hloc.1 i).2.1
  have h_mem_1253 : ∀ i, z i ∈ Y.localRing_1 b q := fun i => (hloc.1 i).1
  have h_mem_1567 : ∀ y ∈ Y.localRing_1 b q, E y ∈ Y.localRing_1 b q := fun y hy => derivation_mem_local_ring_1 E hlo_107 hy
  have eq_zero_of_rat_mul_integral := projective_chart_value_ne_zero hloc
  have hπ := prod_pow_ne_zero_1 hloc
  obtain ⟨w, hw, h_loc_19231⟩ : ∃ w ∈ Y.localRing_1 b q, ∏ i, z i ^ a i = w * projective_chart_value Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ eq_zero_of_rat_mul_integral).symm⟩
  have hfl : projective_chart_value Y₀ g d b₀ l ∈ chart_polynomial_span Y₀ Y g d b₀ b := Submodule.subset_span ⟨l, rfl⟩
  have h1 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i ∈ Y.localRing_1 b q := by
    have e : E (∏ i, z i ^ a i) = E w * projective_chart_value Y₀ g d b₀ l + w * E (projective_chart_value Y₀ g d b₀ l) := by
      rw [h_loc_19231, E.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have e2 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i = E w * (projective_chart_value Y₀ g d b₀ l / ∏ i, z i ^ a i) +
        w * (E (projective_chart_value Y₀ g d b₀ l) / ∏ i, z i ^ a i) := by
      rw [e]; ring
    rw [e2]
    exact local_ring_add_mem (local_ring_mul_mem (h_mem_1567 w hw) (hloc.2.2.2.2 l))
      (local_ring_mul_mem hw (div_monomial_mem_local_ring hloc (h_le_6873 _ hfl)))
  rw [derivation_prod_pow E hz a Finset.univ, mul_div_assoc, div_self hπ, mul_one] at h1
  have h_loc_11310 : ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRing_1 b q :=
    mem_valuation_iff_local_ring.mp (prod_mem fun j _ => mem_valuation_iff_local_ring.mpr (h_mem_1253 j))
  have h2 := local_ring_mul_mem h1 h_loc_11310
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_mul, Finset.sum_mul] at h2
  have h3 : ∑ i ∈ Finset.univ.erase m, (a i : K) * (E (z i) / z i) *
      ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRing_1 b q := by
    refine mem_valuation_iff_local_ring.mp (sum_mem fun i hi => mem_valuation_iff_local_ring.mpr ?_)
    have e : (a i : K) * (E (z i) / z i) * ∏ j ∈ Finset.univ.erase m, z j =
        (a i : K) * E (z i) * ∏ j ∈ (Finset.univ.erase m).erase i, z j := by
      rw [← Finset.mul_prod_erase _ _ hi]
      field_simp [hz i]
    rw [e]
    refine local_ring_mul_mem (local_ring_mul_mem (mem_local_ring_of_mem_chart Y b q (natCast_mem _ _))
      (h_mem_1567 _ (h_mem_1253 i))) ?_
    exact mem_valuation_iff_local_ring.mp (prod_mem fun j _ => mem_valuation_iff_local_ring.mpr (h_mem_1253 j))
  have h4 : (a m : K) * E (z m) * (∏ j ∈ Finset.univ.erase m, z j) / z m ∈ Y.localRing_1 b q := by
    have := sub_mem_local_ring h2 h3
    convert this using 1
    field_simp [hz m]
    ring
  have h5 := (hloc.1 m).2.2 _ (local_ring_mul_mem (mem_local_ring_of_mem_chart Y b q (natCast_mem _ _))
    (h_mem_1567 _ (h_mem_1253 m))) h4
  have ha0 : (a m : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ham.ne')
  have hinv : ((a m : K))⁻¹ ∈ Y.localRing_1 b q := by
    refine mem_local_ring_of_mem_chart Y b q ?_
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  have := local_ring_mul_mem hinv h5
  convert this using 1
  field_simp

theorem exists_local_coordinate_derivations_1 (hK : HasTrdeg_1 k K n) (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l) :
    ∃ (D : Fin n → Derivation k K K) (v : Module.Basis (Fin (n + 1)) K (polynomial_data_5 k K)),
      (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.localRing_1 b q, D m w ∈ Y.localRing_1 b q) ∧
      ⇑v = derivation_polynomial_family_1 (indexed_monomial_value z a) D (Y.x b) ∧
      (∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E (Y.x b) / Y.x b ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / indexed_monomial_value z a m) ∧
      (∀ m, ∃ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal ∧
        (t : K) • v m ∈ chart_submodule_1 Y b (chart_polynomial_span Y₀ Y g d b₀ b)) ∧
      ∀ w ∈ chart_submodule_1 Y b (chart_polynomial_span Y₀ Y g d b₀ b), ∀ m, v.repr w m ∈ Y.localRing_1 b q := by
  classical
  obtain ⟨D, hD, derivation_mem_2, hsum⟩ := exists_local_coordinate_derivations hK hloc
  have hζ : ∀ m, indexed_monomial_value z a m ≠ 0 := fun m => by
    unfold indexed_monomial_value
    split_ifs
    exacts [(hloc.1 m).2.1, one_ne_zero]
  obtain ⟨v, wed_100, h_loc_10914⟩ := exists_basis_of_coordinate_derivations hζ hD hsum
  refine ⟨D, v, hD, derivation_mem_2, wed_100, h_loc_10914, fun m => ?_, fun w hw m => ?_⟩
  · refine Fin.cases ?_ (fun m => ?_) m
    · refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [wed_100, derivation_polynomial_family_1, Fin.cons_zero, OneMemClass.coe_one, one_smul]
      refine exists_chart_preserving_derivation.mpr ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, ?_⟩
      simp only [Derivation.zero_apply, zero_div, add_zero]
      exact one_mem _
    · obtain ⟨t₁, ht₁, h₁⟩ := exists_common_local_denominator (q := q)
        (fun i : Fin (Y.M + 1) => indexed_monomial_value z a m * D m (Y.x i / Y.x b))
        (fun i => local_ring_mul_mem (indexed_monomial_mem_local_ring hloc m)
          (derivation_mem_2 m _ (mem_local_ring_of_mem_chart Y b q (div_coordinate_mem_chart_1 Y b i))))
      obtain ⟨t₂, ht₂, h₂⟩ := exists_common_local_denominator (q := q)
        (fun l' : Fin s => indexed_monomial_value z a m * D m (projective_chart_value Y₀ g d b₀ l') / projective_chart_value Y₀ g d b₀ l)
        (scaled_deriv_chart_value hloc (D m) m (hD m) (derivation_mem_2 m))
      refine ⟨t₁ * t₂, mul_not_mem_prime_of_not_mem ht₁ ht₂, ?_⟩
      have hE : ∀ y ∈ Y.exists_chart_for_parameter_fiber b,
          (((t₁ * t₂ : Y.exists_chart_for_parameter_fiber b) : K) • indexed_monomial_value z a m • D m) y ∈ Y.exists_chart_for_parameter_fiber b := by
        refine derivation_preserves_chart _ fun i => ?_
        have e : (((t₁ * t₂ : Y.exists_chart_for_parameter_fiber b) : K) • indexed_monomial_value z a m • D m) (Y.x i / Y.x b) =
            (t₂ : K) * ((t₁ : K) * (indexed_monomial_value z a m * D m (Y.x i / Y.x b))) := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]; ring
        rw [e]
        exact mul_mem t₂.2 (h₁ i)
      have eq_zero_of_rat_mul_integral := projective_chart_value_ne_zero hloc
      rw [wed_100, derivation_polynomial_family_1, Fin.cons_succ, Prod.smul_mk]
      refine exists_chart_preserving_derivation.mpr ⟨hE, derivation_preserves_chart_span _ hE fun l' => ?_, ?_⟩
      · have e : (((t₁ * t₂ : Y.exists_chart_for_parameter_fiber b) : K) • indexed_monomial_value z a m • D m) (projective_chart_value Y₀ g d b₀ l') =
            ((t₁ : K) * ((t₂ : K) * (indexed_monomial_value z a m * D m (projective_chart_value Y₀ g d b₀ l') /
              projective_chart_value Y₀ g d b₀ l))) * projective_chart_value Y₀ g d b₀ l := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
          field_simp
        rw [e]
        exact (chart_polynomial_span Y₀ Y g d b₀ b).smul_mem ⟨_, mul_mem t₁.2 (h₂ l')⟩
          (Submodule.subset_span ⟨l, rfl⟩)
      · have e : ((t₁ * t₂ : Y.exists_chart_for_parameter_fiber b) : K) • -(indexed_monomial_value z a m * D m (Y.x b) / Y.x b) +
            (((t₁ * t₂ : Y.exists_chart_for_parameter_fiber b) : K) • indexed_monomial_value z a m • D m) (Y.x b) / Y.x b = 0 := by
          simp only [Derivation.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact zero_mem _
  · obtain ⟨E, c⟩ := w
    obtain ⟨hlo_107, h_le_6873, h_loc_22855⟩ := exists_chart_preserving_derivation.mp hw
    refine Fin.cases ?_ (fun m => ?_) m
    · rw [(h_loc_10914 E c).1]
      exact mem_local_ring_of_mem_chart Y b q h_loc_22855
    · rw [(h_loc_10914 E c).2 m]
      unfold indexed_monomial_value
      split_ifs with ham
      · exact log_deriv_coordinate_mem hloc E hlo_107 h_le_6873 m ham
      · rw [div_one]
        exact derivation_mem_local_ring_1 E hlo_107 (hloc.1 m).1

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
