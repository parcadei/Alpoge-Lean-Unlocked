import P.Algebraic_M91589

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open w_arith.V.SchemeSetting_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma mem_localization_of_mem_1 {A : Subalgebra k K} (q : PrimeSpectrum A) {x : K} (hx : x ∈ A) :
    x ∈ localization_at_prime_1 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

private lemma localization_at_prime_add_mem {A : Subalgebra k K} (q : PrimeSpectrum A) {x y : K}
    (hx : x ∈ localization_at_prime_1 A q) (hy : y ∈ localization_at_prime_1 A q) : x + y ∈ localization_at_prime_1 A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, h_loc_18247⟩ := hy
  refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  have h : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast
    ring
  rw [h]
  exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 h_loc_18247)

private lemma localization_at_prime_mul_mem {A : Subalgebra k K} (q : PrimeSpectrum A) {a x : K} (ha : a ∈ A)
    (hx : x ∈ localization_at_prime_1 A q) : a * x ∈ localization_at_prime_1 A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  exact ⟨s, hs, by rw [mul_left_comm]; exact A.mul_mem ha hsx⟩

private lemma coe_ne_zero_of_not_mem_prime {A : Subalgebra k K} (q : PrimeSpectrum A) {s : A}
    (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 := fun h =>
  hs (by rw [show s = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private lemma exists_common_localization_away (hA : differential_spanning_localization_law) {A : Subalgebra k K}
    (q : PrimeSpectrum A) {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ localization_at_prime_1 A q) :
    ∃ s : A, s ∉ q.asIdeal ∧ ∀ i, f i ∈ localization_relation_of_weighted_sum_eq_zero A s := by
  classical
  choose b hb hbf using hf
  have height_bound_prod : (∏ i, b i) ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hb i hi
  refine ⟨∏ i, b i, height_bound_prod, fun i => ?_⟩
  refine ((hA k K A _ (∏ i, b i).2 (coe_ne_zero_of_not_mem_prime q height_bound_prod)).1 (f i)).2 ⟨1, ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Subalgebra.coe_mul,
    mul_comm ((b i : A) : K), mul_assoc]
  exact A.mul_mem (SetLike.coe_mem _) (hbf i)

private lemma differential_span_adjoin {S : Subalgebra k K} {n : ℕ} (z : Fin n → K)
    {T : Set K} (hTS : Algebra.adjoin k T ≤ S)
    (hT : ∀ t ∈ T, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K t = ∑ i, c i • KaehlerDifferential.D k K (z i))
    {x : K} (hx : x ∈ Algebra.adjoin k T) : ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K x = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => exact ⟨0, fun _ => S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, h_ne_zero_817⟩ := hx
    obtain ⟨c', hc', h_arg_6861⟩ := hy
    exact ⟨c + c', fun i => S.add_mem (hc i) (hc' i), by
      simp [h_ne_zero_817, h_arg_6861, add_smul, Finset.sum_add_distrib]⟩
  | mul x y hxm h_loc_22616 hx hy =>
    obtain ⟨c, hc, h_ne_zero_817⟩ := hx
    obtain ⟨c', hc', h_arg_6861⟩ := hy
    refine ⟨fun i => x * c' i + y * c i,
      fun i => S.add_mem (S.mul_mem (hTS hxm) (hc' i)) (S.mul_mem (hTS h_loc_22616) (hc i)), ?_⟩
    rw [Derivation.leibniz, h_ne_zero_817, h_arg_6861, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

theorem fermionic_vacuum_relations_1 : arithmetic_bound_condition := by
  intro hA k K _ _ _ n d y A q z a hfg hL
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := hfg
  have h_loc_18930 : ∀ x ∈ A, x ∈ localization_at_prime_1 A q := fun x hx => mem_localization_of_mem_1 q hx
  have h_mem_251 : ∀ g : G, (g : K) ∈ A := fun g => hG ▸ Algebra.subset_adjoin g.2
  choose c extension_size_le h_ne_zero_817 using fun g : G => hL.span g (h_loc_18930 _ (h_mem_251 g))
  let m : Fin n → K := fun i => (∏ j ∈ Finset.univ.erase i, z j) / z i
  let J : Fin n → Ideal A := fun i =>
    { carrier := {x | (x : K) * m i ∈ localization_at_prime_1 A q}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] using localization_at_prime_add_mem q hx hy
      zero_mem' := by simpa using h_loc_18930 0 A.zero_mem
      smul_mem' := fun r x hx => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] using
          localization_at_prime_mul_mem q r.2 hx }
  choose exists_finite_bihomogeneous_relations h_mem_1227 using fun i => IsNoetherian.noetherian (J i)
  have h_mem_1255 : ∀ i, ∀ g ∈ exists_finite_bihomogeneous_relations i, (g : K) / z i ∈ localization_at_prime_1 A q := fun i g hg => by
    have h_loc_14347 : g ∈ J i := h_mem_1227 i ▸ Ideal.subset_span hg
    exact hL.coprime i g (h_loc_18930 _ g.2) (by rw [mul_div_assoc]; exact h_loc_14347)
  obtain ⟨l, hl, uniform_points_of_field_descent, weight_difference_bound, hmono⟩ := hL.monomial
  let f : Fin n ⊕ (G × Fin n) ⊕ (Σ i, exists_finite_bihomogeneous_relations i) ⊕ Fin d ⊕ Bool → K :=
    Sum.elim z (Sum.elim (fun p => c p.1 p.2) (Sum.elim (fun p => (p.2 : K) / z p.1)
      (Sum.elim (fun j => y j / y l) fun b => cond b
        (field_tower_derivation_property_of_uniformity (fun j => y j / y l) / ∏ i, z i ^ a i) ((∏ i, z i ^ a i) / field_tower_derivation_property_of_uniformity fun j => y j / y l))))
  have hf : ∀ x, f x ∈ localization_at_prime_1 A q := by
    rintro (i | ⟨g, i⟩ | ⟨i, g⟩ | j | (_ | _))
    · exact (hL.mem i).1
    · exact extension_size_le g i
    · exact h_mem_1255 i g g.2
    · exact uniform_points_of_field_descent j
    · exact hmono
    · exact weight_difference_bound
  obtain ⟨s, hsq, hs⟩ := exists_common_localization_away hA q f hf
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem_prime q hsq
  have h_loc_2200 := (hA k K A s s.2 hs0).1
  have h_le_13 : ∀ x ∈ A, x ∈ localization_relation_of_weighted_sum_eq_zero A s := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hinv : (s : K)⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero A s := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_loc_8542 : ∀ x ∈ A, ∃ e : Fin n → K, (∀ i, e i ∈ localization_relation_of_weighted_sum_eq_zero A s) ∧
      KaehlerDifferential.D k K x = ∑ i, e i • KaehlerDifferential.D k K (z i) := by
    intro x hx
    rw [← hG] at hx
    refine differential_span_adjoin z (by rw [hG]; exact fun x hx => h_le_13 x hx)
      (fun t ht => ⟨c ⟨t, ht⟩, fun i => hs (.inr (.inl (⟨t, ht⟩, i))), h_ne_zero_817 ⟨t, ht⟩⟩) hx
  refine ⟨s, hsq, ⟨fun i => ⟨hs (.inl i), (hL.mem i).2⟩, fun w hw => ?_, fun i w hw h_lt_729 => ?_,
    ⟨l, hl, fun j => hs (.inr (.inr (.inr (.inl j)))), hs (.inr (.inr (.inr (.inr true)))),
      hs (.inr (.inr (.inr (.inr false))))⟩⟩⟩
  · refine differential_span_adjoin z le_rfl ?_ hw
    rintro t (rfl | ht)
    · obtain ⟨e, he, h_le_3369⟩ := h_loc_8542 s s.2
      refine ⟨fun i => -((s : K)⁻¹ ^ 2) * e i,
        fun i => mul_mem (neg_mem (pow_mem hinv 2)) (he i), ?_⟩
      rw [Derivation.leibniz_inv, h_le_3369, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · exact h_loc_8542 t ht
  · obtain ⟨e, he⟩ := (h_loc_2200 w).1 hw
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := (h_loc_2200 _).1 h_lt_729
    have h_le_5357 : (s : K) ^ (e + e') * w ∈ A := by
      rw [pow_add, mul_comm ((s : K) ^ e), mul_assoc]
      exact A.mul_mem (A.pow_mem s.2 e') he
    let u : A := ⟨(s : K) ^ (e + e') * w, h_le_5357⟩
    have hu : u ∈ J i := by
      show (s : K) ^ (e + e') * w * m i ∈ localization_at_prime_1 A q
      refine h_loc_18930 _ ?_
      have h : (s : K) ^ (e + e') * w * m i =
          (s : K) ^ e * ((s : K) ^ e' * (w * (∏ j ∈ Finset.univ.erase i, z j) / z i)) := by
        simp only [m]
        ring
      rw [h]
      exact A.mul_mem (A.pow_mem s.2 e) lie_bracket_eq_zero_of_ne
    rw [← h_mem_1227 i] at hu
    have key : ∀ x ∈ Ideal.span (exists_finite_bihomogeneous_relations i : Set A), (x : K) / z i ∈ localization_relation_of_weighted_sum_eq_zero A s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hs (.inr (.inr (.inl ⟨i, x, hx⟩)))
      | zero => simp
      | add x y _ _ hx hy => simpa only [Subalgebra.coe_add, add_div] using add_mem hx hy
      | smul r x _ hx =>
        simpa only [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] using mul_mem (h_le_13 _ r.2) hx
    have hw' : w / z i = ((s : K)⁻¹) ^ (e + e') * ((u : K) / z i) := by
      show w / z i = ((s : K)⁻¹) ^ (e + e') * ((s : K) ^ (e + e') * w / z i)
      rw [mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [hw']
    exact mul_mem (pow_mem hinv _) (key u hu)

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
