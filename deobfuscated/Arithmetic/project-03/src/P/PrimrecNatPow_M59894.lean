import P.SkolemPositivityCriterion_M16422
import P.FiniteRingPrinciple_M13538
import P.IntegerFieldPrinciple_M08907
import P.PositivityBoundMul_M29836
import P.ExpPolynomialCoeffsZeroOfInitialZeros_M43828
import P.SkolemProblemHypothesisHolds_M65044
import P.PositivityBoundMul_M10217
import P.ComputableNatMul_M99389
import P.CyclotomicFieldProperty_M67970

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem recurrence_char_poly_monic_degree_1 {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly_1 a).Monic ∧ (recurrenceCharPoly_1 a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold recurrenceCharPoly_1
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem map_recurrence_char_poly {k : ℕ} (a : Fin k → ℤ) (F : Type*) [Field F] [CharZero F] :
    (recurrence_polynomial k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (recurrenceCharPoly_1 a).map (algebraMap ℚ F) := by
  unfold recurrence_polynomial recurrenceCharPoly_1
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem recurrence_int_cast {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : IsLinearRecurrence_1 a u)
    (R : Type*) [CommRing R] : satisfies_linear_recurrence k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  simp only
  rw [h m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem torsion_bound_mono {a b : ℕ} (h : a ≤ b) : torsionBound_1 a ≤ torsionBound_1 b := by
  unfold torsionBound_1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem root_of_unity_pow_skolem_period {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hK : Module.finrank ℚ K ≤ k.factorial) {ζ : K} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) :
    ζ ^ skolemPeriod_1 k = 1 := by
  obtain ⟨L, h_lt_325, h_le_7039, h_loc_5765⟩ := cyclotomic_field_property K
  obtain ⟨d, hd⟩ := Nat.dvd_factorial h_lt_325 (h_le_7039.trans (torsion_bound_mono hK))
  rw [skolemPeriod_1, hd, pow_mul, h_loc_5765 ζ hζ, one_pow]

theorem embedding_finrank_bound {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsRecurrence_1 k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, positivity_bound (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      positivity_bound (recurrence_length_bound k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, positivity_bound (recurrence_length_bound k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = expPolySum_1 α P m := by
  classical
  obtain ⟨hrec, h0, ha, hu0⟩ := hu
  obtain ⟨hfm, h_loc_13924⟩ := recurrence_char_poly_monic_degree_1 a
  set f := recurrenceCharPoly_1 a with hf
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have h_mem_130 : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have exists_weighted_homogeneous_monic_relation : Module.finrank ℚ M ≤ k.factorial := by
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
    have : CharZero f.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
    have h_loc_18939 : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
    have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨h_loc_18939⟩
    have : IsGalois ℚ f.SplittingField := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
      IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
      _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
      _ ≤ k.factorial := Nat.factorial_le (by
          rw [← h_loc_13924, Nat.card_coe_set_eq]; exact ncard_rootSet_le f _)
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have is_unit_of_matrix_base_change : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact is_unit_of_matrix_base_change ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set g := f.map (algebraMap ℚ M) with hg
  have h_loc_24910 : g.Splits := IsSplittingField.splits M f
  have h_le_1675 : g.natDegree = k := by rw [hg, natDegree_map, h_loc_13924]
  have h_loc_23607 : Multiset.card g.roots = k := by rw [← h_loc_24910.natDegree_eq_card_roots, h_le_1675]
  have hg0 : g ≠ 0 := (hfm.map (algebraMap ℚ M)).ne_zero
  have mem_bot_of_is_algebraic : (recurrence_polynomial k fun i => a (Fin.rev i)).map (Int.castRingHom M) = g :=
    map_recurrence_char_poly a M
  have exi_115 : ∀ x : M, aeval x (recurrence_polynomial k fun i => a (Fin.rev i)) = g.eval x := fun x => by
    rw [← mem_bot_of_is_algebraic]; exact (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → M := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have scaled_root_bound : ∀ s, g.eval (α s) = 0 := fun s =>
    (mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2)
  have eva_108 : ∀ s, α s ≠ 0 := fun s h => by
    have := scaled_root_bound s
    rw [h, ← coeff_zero_eq_eval_zero, hg, coeff_map] at this
    exact h0 ((map_eq_zero_iff _ (algebraMap ℚ M).injective).1 this)
  have h_loc_5756 : ∀ s, positivity_bound (H + 1) (α s) := fun s =>
    skolem_problem_hypothesis_holds M k H _ (fun i => ha _) (α s) (by rw [exi_115]; exact scaled_root_bound s)
  let μ : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hμ : ∑ s, μ s = k := by
    rw [← h_loc_23607, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : M))
  have h_lt_965 : ∀ s, 0 < μ s := fun s => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e s).2)
  obtain ⟨D, P, hD, h_loc_20842, h_loc_13041, hPc, hPe⟩ := skolem_decidability_condition_holds exp_polynomial_coeffs_zero_of_initial_zeros M k H _ α
    μ (fun i : Fin k => u i) hinj eva_108 h_loc_5756 hμ (fun i => hu0 i i.2)
  have h_mem_1963 : ∀ s, (P s).natDegree < μ s := fun s => by
    by_cases h : P s = 0
    · simp [h, h_lt_965 s]
    · exact (natDegree_lt_iff_degree_lt h).2 (h_loc_13041 s)
  have h1 : satisfies_linear_recurrence k (fun i => a (Fin.rev i)) fun m => D * (u m : M) := by
    intro m
    have := recurrence_int_cast hrec M m
    simp only at this ⊢
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ m : ℕ, expPolySum_1 α P m =
      ∑ s, ∑ j ∈ Finset.range (μ s), (P s).coeff j * ((m : M) ^ j * α s ^ m) := by
    intro m
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_eq_sum_range' (h_mem_1963 s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : satisfies_linear_recurrence k (fun i => a (Fin.rev i)) (expPolySum_1 α P) := by
    intro m
    simp only [parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := integer_field_principle M k (fun i => a (Fin.rev i)) (α s) (μ s) (eva_108 s)
      (by rw [mem_bot_of_is_algebraic]; simp only [μ]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
      (Finset.mem_range.1 hj) m
    simp only at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have szp_100 := finite_ring_principle.2 M k (fun i => a (Fin.rev i)) _ _ h1 h2
    (fun m hm => hPe ⟨m, hm⟩)
  have h_le_8696 : g.map τ = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have h_loc_10448 : ∀ x : M, g.eval x = 0 → g.eval (τ x) = 0 := fun x hx => by
    rw [← h_le_8696, eval_map, eval₂_hom, hx, map_zero]
  have h_loc_8810 : ∀ x : M, g.roots.count (τ x) = g.roots.count x := fun x => by
    have is_unit_of_matrix_base_change : g.roots.map τ = g.roots := by
      rw [roots_map_of_injective_of_card_eq_natDegree τ.injective (by rw [h_loc_23607, h_le_1675]), h_le_8696]
    calc g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [is_unit_of_matrix_base_change]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have h_exists_163 : ∀ s, ∃ t, α t = τ (α s) ∧ μ t = μ s := fun s => by
    have hm : τ (α s) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hg0).2 (h_loc_10448 _ (scaled_root_bound s)))
    have hα : α (e.symm ⟨τ (α s), hm⟩) = τ (α s) := by simp [α]
    refine ⟨e.symm ⟨τ (α s), hm⟩, hα, ?_⟩
    simp only [μ]
    rw [hα, h_loc_8810]
  exact ⟨M, inferInstance, inferInstance, σ, τ, S.card, α, μ, D, P, exists_weighted_homogeneous_monic_relation, hστ, hinj, eva_108, h_loc_5756, hμ,
    h_lt_965, h_exists_163, hD, h_loc_20842, h_mem_1963, hPc, fun m => congrFun szp_100 m⟩


theorem positivity_bound_mono {K : Type*} [Field K] {R R' : ℝ} {x : K} (h : R ≤ R')
    (hx : positivity_bound R x) : positivity_bound R' x :=
  ⟨hx.1, fun φ => (hx.2 φ).trans h⟩

theorem map_exp_poly_sum {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ} (α : Fin n → F)
    (P : Fin n → F[X]) (m : ℕ) :
    φ (expPolySum_1 α P m) = expPolySum_1 (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold expPolySum_1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

def extension_bound_1 (k H : ℕ) : ℕ :=
  recurrence_length_bound k H + (H + 1) ^ skolemPeriod_1 k + recurrence_height_bound k H

theorem extension_bound_spec : skolem_positivity_bound_condition extension_bound_1 := by
  intro k H a u hu
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, exists_weighted_homogeneous_monic_relation, hστ, hinj, eva_108, h_loc_5756, hμ, h_lt_965, -, hD, h_loc_20842, h_mem_1963,
    hPc, hPe⟩ := embedding_finrank_bound hu
  refine ⟨K, inferInstance, inferInstance, σ, τ, exists_weighted_homogeneous_monic_relation, hστ, fun r hr => ?_⟩
  have hL : 0 < skolemPeriod_1 k := Nat.factorial_pos _
  have h_le_7841 : ∀ i, μ i ≤ k := fun i =>
    hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnk : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => h_lt_965 i
      _ = k := hμ
  obtain ⟨n', β, Q, -, hβ, h_ne_zero_368, -, h_loc_12144, hQb, hQe⟩ := skolem_recurrence_condition_holds K k H
    (skolemPeriod_1 k) (recurrence_length_bound k H) n α P hnk hinj eva_108 h_loc_5756
    (fun i => (h_mem_1963 i).trans_le (h_le_7841 i)) hPc hL (fun ζ hζ => root_of_unity_pow_skolem_period exists_weighted_homogeneous_monic_relation hζ) r hr
  have hB1 : (recurrence_length_bound k H : ℝ) ≤ extension_bound_1 k H := by
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have submodule_independence : (((H + 1) ^ skolemPeriod_1 k : ℕ) : ℝ) ≤ extension_bound_1 k H := by
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have finite_module_eq : (auxiliary_dimension k H (skolemPeriod_1 k) (recurrence_length_bound k H) : ℝ) ≤
      extension_bound_1 k H := by
    exact_mod_cast Nat.le_add_left _ _
  have h_loc_10266 : σ D ≠ 0 := (map_ne_zero σ).2 hD
  refine ⟨n', β, Q, D, hD, positivity_bound_mono hB1 h_loc_20842,
    fun i => positivity_bound_mono submodule_independence (h_loc_12144 i),
    fun i j => positivity_bound_mono finite_module_eq (hQb i j), ?_, fun i => (map_ne_zero σ).2 (hβ.1 i),
    fun i => ?_, fun m => ?_⟩
  · intro i j h
    by_contra hij
    apply hβ.2 i j hij 1 one_pos
    rw [σ.injective h, pow_one, div_self (hβ.1 j)]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero h_loc_10266))
      ((Polynomial.map_ne_zero_iff σ.injective).2 (h_ne_zero_368 i))
  · have hσ := congrArg σ ((hPe (skolemPeriod_1 k * m + r)).trans (hQe m))
    rw [map_mul, map_intCast, map_exp_poly_sum] at hσ
    unfold expPolySum_1 at hσ ⊢
    simp only [eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ h_loc_10266, one_mul]

theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem factorial_primrec : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem extension_bound_computable : Computable₂ extension_bound_1 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrec_nat_pow.to_comp.comp hf hg
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have hL : Computable fun p : ℕ × ℕ => skolemPeriod_1 p.1 :=
    (skolem_recurrence_condition_holds_1 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hC : Computable fun p : ℕ × ℕ => recurrence_length_bound p.1 p.2 := by
    unfold recurrence_length_bound
    exact mul (factorial_primrec.to_comp.comp hk)
      (pow (mul (pow hk hk) (pow (add hH (.const 1)) hk)) hk)
  have hS : Computable fun p : ℕ × ℕ => recurrence_height_bound p.1 p.2 := by
    unfold recurrence_height_bound auxiliary_dimension
    exact mul (mul (mul (pow hk (.const 2)) (pow (add hH (.const 1)) hL))
      (pow (mul (.const 2) hL) hk)) hC
  exact add (add hC (pow (add hH (.const 1)) hL)) hS

theorem extension_bound_computable_1 : exists_computable_skolem_positivity_bound :=
  ⟨extension_bound_1, extension_bound_computable, extension_bound_spec⟩

end w_arith.Roth_1.Positivity_1
