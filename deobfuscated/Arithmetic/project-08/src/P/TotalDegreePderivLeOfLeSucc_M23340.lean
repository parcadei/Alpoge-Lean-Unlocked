module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial IntermediateField

namespace GeneratedField

section Poly
variable {σ : Type}

theorem exponent_le_total_weight (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem binary_degree_add_single (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem coeff_ne_zero_of_mem_pderiv_support_1 {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]

theorem pderiv_eq_zero_iff_support (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
  classical
  constructor
  · intro h m hm
    by_contra hmo
    have hle : Finsupp.single o 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmo)
    have hc : (pderiv o p).coeff (m - Finsupp.single o 1) = (0 : MvPolynomial σ ℤ).coeff (m - Finsupp.single o 1) := by
      rw [h]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
    have hpos : (((m - Finsupp.single o 1 : σ →₀ ℕ) o : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.1 hm) ((mul_eq_zero.1 (hc.trans (by simp))).resolve_right hpos)
  · intro h
    ext m
    have hz : p.coeff (m + Finsupp.single o 1) = 0 := by
      by_contra hc
      have h' := h _ (mem_support_iff.2 hc)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'
      omega
    rw [coeff_pderiv, hz, zero_mul]
    simp

theorem total_degree_pderiv_add_one_le (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (coeff_ne_zero_of_mem_pderiv_support_1 hm))
  rw [binary_degree_add_single] at hle
  rw [totalDegree, hmax]
  exact hle

theorem total_degree_pderiv_le_of_le_succ (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := total_degree_pderiv_add_one_le o p h
    omega

theorem coefficient_height_pderiv_le (o : σ) (p : MvPolynomial σ ℤ) : coefficient_height (pderiv o p) ≤ p.totalDegree * coefficient_height p := by
  classical
  unfold coefficient_height
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (coeff_ne_zero_of_mem_pderiv_support_1 hm))
        rw [binary_degree_add_single] at hle
        have hmo := exponent_le_total_weight m o
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        have habs : (((m o : ℕ) : ℤ) + 1).natAbs = m o + 1 := by
          have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ ((m o : ℕ) : ℤ) + 1 by positivity)
          omega
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = p.totalDegree * ∑ m ∈ (pderiv o p).support, (p.coeff (m + Finsupp.single o 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ p.totalDegree * ∑ m ∈ p.support, (p.coeff m).natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        have is_unit_of_matrix_base_change := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at is_unit_of_matrix_base_change
        rw [← is_unit_of_matrix_base_change]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (coeff_ne_zero_of_mem_pderiv_support_1 hm)

theorem succ_le_pow_of_two_le_1 {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith

def transform_polynomial_list_1 (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p

theorem coefficient_height_transform_list_le (l : List σ) (p : MvPolynomial σ ℤ) (h : transform_polynomial_list_1 l p ≠ 0) :
    (transform_polynomial_list_1 l p).totalDegree + l.length ≤ p.totalDegree ∧
      coefficient_height (transform_polynomial_list_1 l p) ≤ p.totalDegree ^ l.length * coefficient_height p := by
  induction l with
  | nil => simp [transform_polynomial_list_1]
  | cons o l ih =>
    have h' : pderiv o (transform_polynomial_list_1 l p) ≠ 0 := h
    have hq : transform_polynomial_list_1 l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := total_degree_pderiv_add_one_le o _ h'
    have h4 := coefficient_height_pderiv_le o (transform_polynomial_list_1 l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (transform_polynomial_list_1 l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show coefficient_height (pderiv o (transform_polynomial_list_1 l p)) ≤ p.totalDegree ^ (l.length + 1) * coefficient_height p
      calc coefficient_height (pderiv o (transform_polynomial_list_1 l p)) ≤ (transform_polynomial_list_1 l p).totalDegree * coefficient_height (transform_polynomial_list_1 l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * coefficient_height p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * coefficient_height p := by ring

theorem projective_condition_transform_list {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : projective_point_field_condition X c p) (l : List σ)
    (h : transform_polynomial_list_1 l p ≠ 0) : projective_point_field_condition X (c * c + c) (transform_polynomial_list_1 l p) := by
  obtain ⟨h1, h2⟩ := coefficient_height_transform_list_le l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have h_subset_83 := succ_le_pow_of_two_le_1 hX c
  calc coefficient_height (transform_polynomial_list_1 l p) ≤ p.totalDegree ^ l.length * coefficient_height p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h_subset_83 c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]

theorem transform_support_exponent_eq_zero (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (transform_polynomial_list_1 l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (transform_polynomial_list_1 l p)).support := hm
    have h := ih _ (mem_support_iff.2 (coeff_ne_zero_of_mem_pderiv_support_1 hm'))
    rw [Finsupp.add_apply] at h
    omega

theorem pderiv_eq_zero_of_transform {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, transform_polynomial_list_1 l p ≠ 0 ∧ aeval u (transform_polynomial_list_1 l p) = 0 ∧
      ∀ o, aeval u (pderiv o (transform_polynomial_list_1 l p)) = 0 → pderiv o (transform_polynomial_list_1 l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, transform_polynomial_list_1 l p ≠ 0 ∧ aeval u (transform_polynomial_list_1 l p) = 0 ∧
      (transform_polynomial_list_1 l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, hlo_200, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, hlo_200, hlu, fun o ho => ?_⟩
  by_contra eva_108
  have hlt := total_degree_pderiv_add_one_le o _ eva_108
  exact Nat.find_min hex (m := (pderiv o (transform_polynomial_list_1 l p)).totalDegree) (by omega) ⟨o :: l, eva_108, ho, rfl⟩

end Poly

section Jacobian

theorem rename_nonzero_polynomial_relation (projective_scalar_extension : intermediate_integrality_condition) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (h_loc_16678 : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, hlo_200, hlu, stable_subspace_of_commuting_span⟩ := pderiv_eq_zero_of_transform u Q hQ h_loc_16678
  have hme_109 : ∀ o, o ∉ Set.range e → pderiv o (transform_polynomial_list_1 l Q) = 0 := fun o ho =>
    (pderiv_eq_zero_iff_support o _).2 (transform_support_exponent_eq_zero o Q ((pderiv_eq_zero_iff_support o Q).1 (hout o ho)) l)
  have szp_100 : ∃ a, aeval u (pderiv (e a) (transform_polynomial_list_1 l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (transform_polynomial_list_1 l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact stable_subspace_of_commuting_span _ (hno a)
      · exact hme_109 o ho
    have hsupp : ∀ m ∈ (transform_polynomial_list_1 l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (pderiv_eq_zero_iff_support o _).1 (hz o) m hm
    have hR : transform_polynomial_list_1 l Q = C ((transform_polynomial_list_1 l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (transform_polynomial_list_1 l Q).coeff 0 ≠ 0 := fun h0 => hlo_200 (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := szp_100
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (transform_polynomial_list_1 l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have h_loc_16502 := projective_scalar_extension K ι (D i) u (transform_polynomial_list_1 l Q)
  rw [hlu, map_zero] at h_loc_16502
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (transform_polynomial_list_1 l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (transform_polynomial_list_1 l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (transform_polynomial_list_1 l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [hme_109 o hno, map_zero, zero_mul]
    _ = 0 := h_loc_16502.symm

theorem derivation_det_comparison (projective_scalar_extension : intermediate_integrality_condition) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : projective_point_field_condition X c P₀)
    (wed_100 : aeval v P₀ = 0) :
    ∃ P, projective_point_field_condition X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, hlo_200, hlv, stable_subspace_of_commuting_span⟩ := pderiv_eq_zero_of_transform v P₀ hP₀ wed_100
  refine ⟨_, projective_condition_transform_list hX hs l hlo_200, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine rename_nonzero_polynomial_relation projective_scalar_extension D v some (Option.some_injective _) _ hlo_200 hlv fun o ho => ?_
    cases o with
    | none => exact stable_subspace_of_commuting_span none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have dif_105 := rename_nonzero_polynomial_relation projective_scalar_extension D v e he _ hlo_200 hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact stable_subspace_of_commuting_span _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert dif_105 using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl

end Jacobian

end GeneratedField

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
