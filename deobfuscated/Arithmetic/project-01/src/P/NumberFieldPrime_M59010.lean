import P.SeparatedBasisData_M52151

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1

namespace torus_retraction_condition

variable {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)}

def torus_action_subgroup {g k : ℕ} (X : ComplexTorusAction g k Γ) (σ : Γ) : AddSubgroup (V (Fin g) × V (Fin g)) :=
  AddSubgroup.ofSub {q | X.paired_label_condition σ q.1 q.2}
    (let ⟨a', h⟩ := differential_of_matrix_submodule prime_ideal_condition_holds_2 g k Γ X σ 0; ⟨(0, a'), h⟩)
    fun x hx y hy => by
      change X.paired_label_condition σ (x + -y).1 (x + -y).2
      simp only [← sub_eq_add_neg]
      exact complex_matrix_of_submodule_data prime_ideal_condition_holds_2 (differential_of_matrix_submodule prime_ideal_condition_holds_2) (matrix_submodule_implication prime_ideal_condition_holds_2) g k Γ X σ _ _ _ _ hx hy

theorem mem_paired_labels_iff {X : ComplexTorusAction g k Γ} {σ : Γ} {q : V (Fin g) × V (Fin g)} :
    q ∈ torus_action_subgroup X σ ↔ X.paired_label_condition σ q.1 q.2 :=
  Iff.rfl

theorem lattice_quotient_torsion (X : ComplexTorusAction g k Γ) (a : auxiliary_index_type (Fin g)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • (a : auxiliary_index_type (Fin g) ⧸ X.lattice) = 0 := by
  obtain ⟨m, m₀, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
  refine ⟨k * m, mul_ne_zero X.ne_zero m₀, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
  exact X.exponent _ hm

variable {X : ComplexTorusAction g k Γ} {W : ComplexTorusAction G 1 Γ} {ψ : Fin 8 → Hom X W} {χ : Hom W X} {i₀ : Fin 8}

theorem real_map_mem_period_subgroup (χ : Hom W X) {x : V (Fin G)} (h : x ∈ W.period_subgroup_locus) : χ.real x ∈ X.period_subgroup_locus := by
  obtain ⟨a, ha, rfl⟩ := (ComplexTorusAction.mem_period_lattice_iff (X := W)).1 h
  exact (ComplexTorusAction.mem_period_lattice_iff (X := X)).2 ⟨χ.exists_bounded_rational_representation a, χ.lattice a ha, (χ.real_reindex a).symm⟩

theorem lattice_sum_equivariant (σ : Γ) (a : Fin 8 → auxiliary_index_type (Fin g))
    (h : ∀ i, X.action σ (a i : auxiliary_index_type (Fin g) ⧸ X.lattice) = a i) :
    W.action σ ((∑ i, (ψ i).exists_bounded_rational_representation (a i) : auxiliary_index_type (Fin G)) : auxiliary_index_type (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).exists_bounded_rational_representation (a i) : auxiliary_index_type (Fin G)) := by
  rw [QuotientAddGroup.mk_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (ψ i).action σ _ _ (h i)


theorem paired_label_condition_map (hs : ScalarRetractionFamily ψ χ i₀) (σ : Γ) {b b' : V (Fin G)} (h : W.paired_label_condition σ b b') :
    X.paired_label_condition σ (χ.real b) (χ.real b') := by
  obtain ⟨d, -, hd⟩ := hs.scalar
  obtain ⟨a, rfl⟩ := hs.real b
  choose a' ha' using fun i => differential_of_matrix_submodule prime_ideal_condition_holds_2 _ _ _ X σ (a i)
  have un := matrix_submodule_implication prime_ideal_condition_holds_2
  have hW : W.paired_label_condition σ (∑ i, (ψ i).real (a i)) (∑ i, (ψ i).real (a' i)) := by
    have := mem_paired_labels_iff.1 (sum_mem fun i _ =>
      mem_paired_labels_iff.2 (number_field_ideal_condition_15.paired_label_condition_map_1 (hs.embedding i) (ha' i)) :
        ∑ i, ((ψ i).real (a i), (ψ i).real (a' i)) ∈ torus_action_subgroup W σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have hX : X.paired_label_condition σ (∑ i, d i • a i) (∑ i, d i • a' i) := by
    have := mem_paired_labels_iff.1 (sum_mem fun i _ => zsmul_mem (mem_paired_labels_iff.2 (ha' i)) (d i) :
        ∑ i, d i • (a i, a' i) ∈ torus_action_subgroup X σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have e : ∀ c : Fin 8 → V (Fin g), χ.real (∑ i, (ψ i).real (c i)) = ∑ i, d i • c i := fun c => by
    simp [map_sum, hd]
  have hp := real_map_mem_period_subgroup χ (((un _ _ _ W σ).1 _ _ _ _ hW (by rw [sub_self]; exact zero_mem _)).1 h)
  rw [map_sub, e] at hp
  rw [e]
  exact ((un _ _ _ X σ).1 _ _ _ _ hX (by rw [sub_self]; exact zero_mem _)).2 hp

theorem finite_ring_condition_of_retraction (hs : ScalarRetractionFamily ψ χ i₀) {e : Alg_100 →+* ℂ} (h : torus_embedding_condition_1 X e) : torus_embedding_condition_1 W e := by
  intro n n₀
  let v : Bool × Fin G → auxiliary_index_type (Fin G) := fun t =>
    if t.1 then (Pi.single t.2 (n : ℚ)⁻¹, 0) else (0, Pi.single t.2 (n : ℚ)⁻¹)
  choose a ha using fun t => hs.exists_bounded_rational_representation (v t)
  choose m m₀ hm using fun q : (Bool × Fin G) × Fin 8 => lattice_quotient_torsion X (a q.1 q.2)
  obtain ⟨Z, int_109⟩ := h (∏ q, m q) (Finset.prod_ne_zero_iff.2 fun q _ => m₀ q)
  refine ⟨Z, fun σ hσ y hy => ?_⟩
  have fix : ∀ t, W.action σ (v t : auxiliary_index_type (Fin G) ⧸ W.lattice) = v t := fun t => by
    rw [ha t]
    refine lattice_sum_equivariant σ _ fun i => int_109 σ hσ _ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (t, i))
    rw [hc, mul_comm, mul_smul, hm, smul_zero]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨l, hl⟩ := IntegralPolynomials_4.mem_lattice_iff_int_pair.1
    (W.le ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy)))
  have n₁ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have hc : c = ∑ t, (if t.1 then l.1 t.2 else l.2 t.2) • v t := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun (congrArg Prod.fst hl) i
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.fst_sum, Pi.single_apply, ← this]
      field_simp
    · have := congrFun (congrArg Prod.snd hl) i
      rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.snd_sum, Pi.single_apply, ← this]
      field_simp
  rw [hc, QuotientAddGroup.mk_sum, map_sum]
  simp only [QuotientAddGroup.mk_zsmul, map_zsmul, fix]

theorem prime_condition_of_hom (hs : ScalarRetractionFamily ψ χ i₀) {σ : Γ} {p : ℕ} (hp : p.Prime) (h : X.prime_action_condition σ p) :
    W.prime_action_condition σ p := by
  intro n y hn hy
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a, rfl⟩ := hs.exists_bounded_rational_representation c
  choose m m₀ hm using fun i => lattice_quotient_torsion X (a i)
  set M := ∏ i, m i
  have hM : ∀ i, M • (a i : auxiliary_index_type (Fin g) ⧸ X.lattice) = 0 := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [show M = m i * c from hc, mul_comm, mul_smul, hm, smul_zero]
  have M₀ : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => m₀ i
  have n₀ : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set u := (p ^ M.factorization p) ^ n.totient
  have hu : u • ((∑ i, (ψ i).exists_bounded_rational_representation (a i) : auxiliary_index_type (Fin G)) : auxiliary_index_type (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).exists_bounded_rational_representation (a i) : auxiliary_index_type (Fin G)) :=
    (nsmul_eq_nsmul_iff_modEq.2 ((Nat.ModEq.pow_totient (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hy))).trans (one_nsmul _)
  have fix : ∀ i, X.action σ ((u • a i : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice) = (u • a i : auxiliary_index_type (Fin g)) := by
    intro i
    refine h (M / p ^ M.factorization p) _ ((Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp M₀)) ?_
    obtain ⟨r, hr⟩ : p ^ M.factorization p ∣ u := dvd_pow_self _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero n₀)).ne'
    have hu' : M / p ^ M.factorization p * u = r * M := by
      calc M / p ^ M.factorization p * u = r * (p ^ M.factorization p * (M / p ^ M.factorization p)) := by
            rw [hr]; ring
        _ = r * M := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    rw [QuotientAddGroup.mk_nsmul, ← mul_smul, hu', mul_smul, hM, smul_zero]
  have e : (u • ∑ i, (ψ i).exists_bounded_rational_representation (a i) : auxiliary_index_type (Fin G)) = ∑ i, (ψ i).exists_bounded_rational_representation (u • a i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm
  rw [← hu, ← QuotientAddGroup.mk_nsmul, e, lattice_sum_equivariant σ _ fix]

end torus_retraction_condition

theorem number_field_prime_1 : torus_retraction_condition := fun _ _ _ _ _ _ _ _ _ hs =>
  ⟨fun _ => torus_retraction_condition.finite_ring_condition_of_retraction hs, fun _ =>
    ⟨fun _ _ => torus_retraction_condition.paired_label_condition_map hs _, fun _ hp => torus_retraction_condition.prime_condition_of_hom hs hp⟩⟩

end NumberFieldEmbeddings_1.RelativeForm_1
