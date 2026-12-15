module
public import P.WittLiftSubtractionCompatibility_M59692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonzero_polynomial_principle_of_degree_bound
open MvPolynomial

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : ProjectiveLawRepresentation law V)

def degree_bounded_map (α : V → V) (D : ℕ) : Prop :=
  ∃ (N : ℕ) (g : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1)) κ), (∀ j l, (g j l).totalDegree ≤ D) ∧
    (∀ {v x}, c.Has v x → ∃ j, (fun l => eval x (g j l)) ≠ 0) ∧
    ∀ {v x}, c.Has v x → ∀ j, (fun l => eval x (g j l)) ≠ 0 → c.Has (α v) fun l => eval x (g j l)

def polynomial_law_degree (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin (r + 1) => (law p.1 p.2).totalDegree

variable {c}

private theorem bounded_polynomial_cover {α : V → V} {D : ℕ} {ι : Type} [Fintype ι]
    (g : ι → Fin (r + 1) → MvPolynomial (Fin (r + 1)) κ) (exists_weighted_homogeneous_monic_relation : ∀ j l, (g j l).totalDegree ≤ D)
    (hc : ∀ {v x}, c.Has v x → ∃ j, (fun l => eval x (g j l)) ≠ 0)
    (hs : ∀ {v x}, c.Has v x → ∀ j, (fun l => eval x (g j l)) ≠ 0 → c.Has (α v) fun l => eval x (g j l)) :
    degree_bounded_map c α D :=
  ⟨Fintype.card ι, fun j => g ((Fintype.equivFin ι).symm j), fun j l => exists_weighted_homogeneous_monic_relation _ l,
    fun hx => let ⟨j, hj⟩ := hc hx; ⟨Fintype.equivFin ι j, by simpa using hj⟩, fun hx _ hj => hs hx _ hj⟩

private theorem total_degree_bind_linear_le_2 {σ τ : Type} (f : σ → MvPolynomial τ κ) (p : MvPolynomial σ κ) {D : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ D) : (bind₁ f p).totalDegree ≤ p.totalDegree * D := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * D :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

theorem degree_bounded_map.mono {α : V → V} {D D' : ℕ} (h : degree_bounded_map c α D) (hD : D ≤ D') :
    degree_bounded_map c α D' := by
  obtain ⟨N, g, exists_weighted_homogeneous_monic_relation, hc, hs⟩ := h
  exact ⟨N, g, fun j l => (exists_weighted_homogeneous_monic_relation j l).trans hD, hc, hs⟩

variable (c) in
theorem degree_bounded_map_id : degree_bounded_map c id 1 := by
  refine bounded_polynomial_cover (ι := Unit) (fun _ l => X l) (fun _ l => by simp) (fun hx => ⟨(), ?_⟩)
    (fun hx _ _ => ?_)
  · simpa using c.ne_zero hx
  · simpa using hx

theorem degree_bounded_map.fg_adjoin_and_is_transcendence_basis {α β : V → V} {D D' : ℕ} (hα : degree_bounded_map c α D) (hβ : degree_bounded_map c β D') :
    degree_bounded_map c (fun v => α v - β v) ((polynomial_law_degree law + 2) * max D D') := by
  obtain ⟨N, g, hg, mem_bot_of_is_algebraic, hgs⟩ := hα
  obtain ⟨N', h, hh, h_loc_6867, h_loc_3445⟩ := hβ
  have heval : ∀ (a : Fin N) (b : Fin N') (x : Fin (r + 1) → κ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ),
      eval x (bind₁ (Sum.elim (g a) (h b)) p) =
        eval (Sum.elim (fun l => eval x (g a l)) fun l => eval x (h b l)) p := by
    intro a b x p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p s hp => cases s <;> simp [hp]
  refine bounded_polynomial_cover (ι := Fin n × Fin N × Fin N' × Fin (r + 1) × Fin (r + 1))
    (fun k l => g k.2.1 k.2.2.2.1 * h k.2.2.1 k.2.2.2.2 * bind₁ (Sum.elim (g k.2.1) (h k.2.2.1)) (law k.1 l))
    (fun k l => ?_) (fun {v x} hx => ?_) (fun {v x} hx k hk => ?_)
  · obtain ⟨j, a, b, i, i'⟩ := k
    have h_loc_11455 : (law j l).totalDegree ≤ polynomial_law_degree law :=
      Finset.le_sup (f := fun p : Fin n × Fin (r + 1) => (law p.1 p.2).totalDegree) (Finset.mem_univ (j, l))
    have hsub := total_degree_bind_linear_le_2 (Sum.elim (g a) (h b)) (law j l) (D := max D D') (by
      rintro (s | s)
      · exact (hg a s).trans (le_max_left _ _)
      · exact (hh b s).trans (le_max_right _ _))
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add (totalDegree_mul _ _) hsub).trans ?_
    have h1 := hg a i
    have h2 := hh b i'
    have h3 := Nat.mul_le_mul_right (max D D') h_loc_11455
    nlinarith [le_max_left D D', le_max_right D D']
  · obtain ⟨a, ha⟩ := mem_bot_of_is_algebraic hx
    obtain ⟨b, hb⟩ := h_loc_6867 hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨i', hi'⟩ := Function.ne_iff.mp hb
    obtain ⟨j, l, hl⟩ := c.complete (hgs hx a ha) (h_loc_3445 hx b hb)
    refine ⟨(j, a, b, i, i'), Function.ne_iff.mpr ⟨l, ?_⟩⟩
    simp only [eval_mul, heval, Pi.zero_apply]
    exact mul_ne_zero (mul_ne_zero hi hi') hl
  · obtain ⟨j, a, b, i, i'⟩ := k
    simp only [eval_mul, heval] at hk ⊢
    set L : Fin (r + 1) → κ := fun l => eval (Sum.elim (fun l => eval x (g a l)) fun l => eval x (h b l)) (law j l)
    have hA : eval x (g a i) ≠ 0 := fun h0 => hk (funext fun l => by simp [h0])
    have hB : eval x (h b i') ≠ 0 := fun h0 => hk (funext fun l => by simp [h0])
    have hL : L ≠ 0 := fun h0 => hk (funext fun l => by
      have h1 := congrFun h0 l
      simp only [L, Pi.zero_apply] at h1
      simp [h1])
    have h_loc_2332 : (fun l => eval x (g a l)) ≠ 0 := Function.ne_iff.mpr ⟨i, hA⟩
    have h_le_6741 : (fun l => eval x (h b l)) ≠ 0 := Function.ne_iff.mpr ⟨i', hB⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hL
    have hdiff := c.sound (hgs hx a h_loc_2332) (h_loc_3445 hx b h_le_6741) j l hl
    refine (c.base_change_iff_point_condition hdiff).mpr ⟨eval x (g a i) * eval x (h b i'), mul_ne_zero hA hB, ?_⟩
    funext l
    simp [L]

variable (c) in
theorem power_action_on_coordinates {q : ℕ} (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q)
    (i : ℕ) : degree_bounded_map c ⇑(π ^ i) (q ^ i) := by
  have key : ∀ i v x, c.Has v x → c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
    intro i
    induction i with
    | zero => intro v x hx; simpa using hx
    | succ i ih =>
      intro v x hx
      rw [pow_succ', Module.End.mul_apply]
      simpa [← pow_mul, pow_succ] using hπ _ _ (ih v x hx)
  refine bounded_polynomial_cover (ι := Unit) (fun _ l => X l ^ q ^ i) (fun _ l => by simp)
    (fun hx => ⟨(), ?_⟩) (fun hx _ _ => by simpa using key i _ _ hx)
  obtain ⟨l, hl⟩ := Function.ne_iff.mp (c.ne_zero hx)
  exact Function.ne_iff.mpr ⟨l, by simp only [map_pow, eval_X, Pi.zero_apply]; exact pow_ne_zero _ hl⟩


private theorem degree_bounded_map.functional_sub_le_of_replacement {α β : V → V} {D : ℕ} (hα : degree_bounded_map c α D)
    (hβ : degree_bounded_map c β D) : degree_bounded_map c (fun v => α v - β v) ((polynomial_law_degree law + 2) * D) := by
  simpa using hα.fg_adjoin_and_is_transcendence_basis hβ

private theorem degree_bounded_map.exists_bounded_local_ideal_expansion {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) :
    degree_bounded_map c (fun _ => 0) ((polynomial_law_degree law + 2) * d) := by
  simpa using hP.functional_sub_le_of_replacement hP

private theorem degree_bounded_nsmul {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) :
    ∀ t m : ℕ, m < 2 ^ t → degree_bounded_map c (fun v => m • P v) ((polynomial_law_degree law + 2) ^ (4 * t + 1) * d) := by
  set E := polynomial_law_degree law + 2
  have number_field_polynomial_4 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using hP.exists_bounded_local_ideal_expansion
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_le_1245 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have h_loc_3274 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right number_field_polynomial_4 (show 1 ≤ 4 * t + 1 by omega))
    have h_loc_3018 : A ≤ E * A := Nat.le_mul_of_pos_left A number_field_polynomial_4
    have ten_101 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have int_109 := hP.exists_bounded_local_ideal_expansion.mono h_loc_3274
    have hneg : degree_bounded_map c (fun v => -(k • P v)) (E * A) := by simpa using int_109.functional_sub_le_of_replacement hK
    have heven : degree_bounded_map c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := (hK.mono h_loc_3018).functional_sub_le_of_replacement hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_loc_19667 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right number_field_polynomial_4 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [ten_101]; exact heven.mono h_loc_19667
    · have h_loc_2261 : degree_bounded_map c (fun v => -P v) (E * A) := by simpa using int_109.functional_sub_le_of_replacement (hP.mono h_le_1245)
      have h := heven.functional_sub_le_of_replacement (h_loc_2261.mono (Nat.le_mul_of_pos_left _ number_field_polynomial_4))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, ten_101]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right number_field_polynomial_4 (by norm_num))

private theorem degree_bounded_map_smul {P : V → V} {d : ℕ} (hP : degree_bounded_map c P d) {s : ℕ} {a : ℤ}
    (ha : |a| < 2 ^ s) : degree_bounded_map c (fun v => a • P v) ((polynomial_law_degree law + 2) ^ (4 * s + 2) * d) := by
  have number_field_polynomial_4 : 0 < polynomial_law_degree law + 2 := by omega
  have ten_101 : (polynomial_law_degree law + 2) ^ (4 * s + 2) * d =
      (polynomial_law_degree law + 2) * ((polynomial_law_degree law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := degree_bounded_nsmul hP s m hm
    simp only [natCast_zsmul]
    rw [ten_101]
    exact h.mono (Nat.le_mul_of_pos_left _ number_field_polynomial_4)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := degree_bounded_nsmul hP s m hm
    have int_109 := hP.exists_bounded_local_ideal_expansion.mono (Nat.mul_le_mul_right d (show polynomial_law_degree law + 2 ≤ (polynomial_law_degree law + 2) ^ (4 * s + 1) by
      simpa using Nat.pow_le_pow_right number_field_polynomial_4 (show 1 ≤ 4 * s + 1 by omega)))
    rw [ten_101]
    simpa using int_109.functional_sub_le_of_replacement h

private theorem degree_bounded_map_sum_range {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, degree_bounded_map c (f i) D) →
      degree_bounded_map c (fun v => ∑ i ∈ Finset.range (n + 1), f i v) ((polynomial_law_degree law + 2) ^ (3 * n) * D) := by
  set E := polynomial_law_degree law + 2
  have number_field_polynomial_4 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have int_109 := (hf 0 (by omega)).exists_bounded_local_ideal_expansion
    have hneg : degree_bounded_map c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using int_109.functional_sub_le_of_replacement ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D number_field_polynomial_4))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right number_field_polynomial_4 (by omega))
    have submodule_independence : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right number_field_polynomial_4 (by omega))
    have h := (hS.mono hB1).functional_sub_le_of_replacement (hneg.mono submodule_independence)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c) in
theorem degree_bound_of_endomorphism {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) :
    ∃ M : ℕ, 0 < M ∧ ∀ K : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ (s : ℕ) (φ : Polynomial ℤ), φ.natDegree ≤ K →
      (∀ i, |φ.coeff i| < 2 ^ s) → degree_bounded_map c ⇑(Polynomial.aeval π φ) (C * M ^ s) := by
  have hQ : 0 < max q 1 := by omega
  refine ⟨(polynomial_law_degree law + 2) ^ 4, by positivity, fun K => ⟨(polynomial_law_degree law + 2) ^ (3 * K + 2) * max q 1 ^ K,
    by positivity, fun s φ hK h_loc_16179 => ?_⟩⟩
  have h_loc_5629 : ∀ i ≤ K, degree_bounded_map c (fun v => φ.coeff i • (π ^ i) v)
      ((polynomial_law_degree law + 2) ^ (4 * s + 2) * max q 1 ^ K) := fun i hi =>
    degree_bounded_map_smul ((power_action_on_coordinates c π hπ i).mono
      ((Nat.pow_le_pow_left (le_max_left q 1) i).trans (Nat.pow_le_pow_right hQ hi))) (h_loc_16179 i)
  have hsum := degree_bounded_map_sum_range (f := fun i v => φ.coeff i • (π ^ i) v) K h_loc_5629
  have h_loc_24996 : ⇑(Polynomial.aeval π φ) = fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h_loc_24996]
  refine hsum.mono (le_of_eq ?_)
  generalize polynomial_law_degree law + 2 = E
  rw [← pow_mul]
  ring

end Corollaries_1.LogCotangent_1.nonzero_polynomial_principle_of_degree_bound
