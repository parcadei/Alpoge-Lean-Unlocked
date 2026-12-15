import P.SmoothDiscriminantChart_M72512
import P.WittInverseCoeffClearingCondition_M62833
import P.MapUniversalWittPolynomial_M24978
import P.TotalDegreePderivLeOfLeSucc_M53921

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)

namespace phase_polynomial_transfer

section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}

theorem eval_frobenius_scaling {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : WittCoordinateLift p ι R) (Q : Pol_101 K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

omit [Fact p.Prime] in
theorem ev_eq_of_truncate_eq {R : Type} [CommRing R] [Algebra K R] {z z' : WittCoordinateLift p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : Pol_101 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : RelationTerm fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval

section h_arg_8631
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem truncate_eq_iff_coeff_eq {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

theorem truncate_eval_congr {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end h_arg_8631

section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}

omit [Fact p.Prime] in
theorem index_add {κ : Type} (I J : Mat_100 fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]

variable (p m Γ) in
def truncation_ideal (L : ℕ) (S κ : Type) [CommRing S] : Ideal (Pol_101 S fun _ : κ => m + 1) where
  carrier := {f | ∀ I, index p m Γ I < L → f.coeff I = 0}
  add_mem' := by
    intro f g hf hg I hI
    simp [hf I hI, hg I hI]
  zero_mem' := by
    intro I _
    simp
  smul_mem' := by
    classical
    intro c f hf I hI
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
    have hle : index p m Γ weighted_polynomial_degree.2 ≤ index p m Γ I := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, index_add]
      omega
    rw [hf _ (lt_of_le_of_lt hle hI), mul_zero]

omit [Fact p.Prime] in
theorem mem_truncation_ideal_iff {L : ℕ} {S κ : Type} [CommRing S] {f : Pol_101 S fun _ : κ => m + 1} :
    f ∈ truncation_ideal p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl

def graded_piece (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥

variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

theorem mem_trivial_filtration_iff {x : S} {n : ℤ} : x ∈ graded_piece K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [graded_piece, h, not_lt.2 h]
  · simp [graded_piece, h, lt_of_not_ge h]

omit [Fact p.Prime] in
theorem graded_piece_one_and_mul : Monotone (graded_piece K S) ∧ (1 : S) ∈ graded_piece K S 0 ∧
    ∀ a b, graded_piece K S a * graded_piece K S b ≤ graded_piece K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [graded_piece], fun a b => ?_⟩
  · unfold graded_piece
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold graded_piece
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega

def power_mul_truncated_linear_weight (p m Γ : ℕ) {κ : Type} (v : RelationTerm fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

omit [Fact p.Prime] in
theorem relation_weight_eq_index (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, power_mul_truncated_linear_weight, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl

variable (p m Γ K) in
def witt_filtration_condition (γ : ℤ) (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    graded_piece K S (Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I - p ^ j * (γ - 2 * j))

theorem witt_filtration_zero (γ : ℤ) : witt_filtration_condition p m Γ K γ
    (0 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

omit [Fact p.Prime] in
theorem witt_filtration_condition.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (ha : witt_filtration_condition p m Γ K γ a) : witt_filtration_condition p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [mem_trivial_filtration_iff] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [Fact p.Prime] in
theorem relation_term_weight_nonneg (I : Mat_100 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I := by
  rw [relation_weight_eq_index]
  exact Int.natCast_nonneg _

theorem witt_constant_condition (s : WittVector p S) :
    witt_filtration_condition p m Γ K 0 (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, mem_trivial_filtration_iff]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl

theorem witt_filtration_one : witt_filtration_condition p m Γ K 0 (1 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  simpa using witt_constant_condition (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)

omit [Fact p.Prime] in
theorem witt_filtration_universal_polynomial (a : κ) : witt_filtration_condition p m Γ K Γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [mem_trivial_filtration_iff]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (power_mul_truncated_linear_weight p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : RelationTerm fun _ : κ => m + 1) 1) =
        power_mul_truncated_linear_weight p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : RelationTerm fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [power_mul_truncated_linear_weight] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading

section h_arg_13590
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

theorem exists_witt_filtration (hSub : CharacteristicPhaseAction) :
    (∀ γ (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), witt_filtration_condition p m Γ K γ a →
      witt_filtration_condition p m Γ K γ b → witt_filtration_condition p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), witt_filtration_condition p m Γ K γ a →
      witt_filtration_condition p m Γ K γ' b → witt_filtration_condition p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := graded_piece_one_and_mul (K := K) (S := S)
  obtain ⟨log_height_add_le_of_finrank_le, height_bound_prod, -⟩ := hSub p m K S κ (graded_piece K S) (power_mul_truncated_linear_weight p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (log_height_add_le_of_finrank_le γ a b ha hb).1, height_bound_prod⟩

theorem witt_filtration_sum (hSub : CharacteristicPhaseAction) {α : Type} (s : Finset α)
    (f : α → WittVector p (Pol_101 S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, witt_filtration_condition p m Γ K γ (f i)) : witt_filtration_condition p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_filtration_zero γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (exists_witt_filtration hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_filtration_prod (hSub : CharacteristicPhaseAction) {α : Type} (s : Finset α)
    (f : α → WittVector p (Pol_101 S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, witt_filtration_condition p m Γ K (γ i) (f i)) :
    witt_filtration_condition p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_filtration_one (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (exists_witt_filtration hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_filtration_pow (hSub : CharacteristicPhaseAction) {γ : ℤ} {a : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (ha : witt_filtration_condition p m Γ K γ a) (n : ℕ) : witt_filtration_condition p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using witt_filtration_one (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (exists_witt_filtration hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring

theorem witt_filtration_of_support_degree (hSub : CharacteristicPhaseAction) {α : Type}
    (z : α → WittVector p (Pol_101 S fun _ : κ => m + 1)) (hz : ∀ l, witt_filtration_condition p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    witt_filtration_condition p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine witt_filtration_sum hSub _ _ _ fun e he => ?_
  have h_loc_5629 := (exists_witt_filtration hSub).2 _ _ _ _ (witt_constant_condition (P.coeff e))
    (witt_filtration_prod hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        witt_filtration_pow hSub (hz i) (e i))
  refine h_loc_5629.mono ?_
  have exists_weighted_homogeneous_monic_relation : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation (Int.natCast_nonneg Γ)

theorem witt_filtration_matrix_lift (hSub : CharacteristicPhaseAction) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    witt_filtration_condition p m Γ K Γ (witt_lift_of_matrix p m v l) := by
  refine witt_filtration_sum hSub _ _ _ fun a _ => ?_
  simpa using (exists_witt_filtration hSub).2 _ _ _ _ (witt_constant_condition (v l a)) (witt_filtration_universal_polynomial a)
end h_arg_13590

end phase_polynomial_transfer

open phase_polynomial_transfer in
theorem phase_polynomial_transfer_holds : phase_polynomial_transfer := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (Pol_101 S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (witt_lift_of_matrix p m v) (aeval (witt_substitution_family p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (deform_witt_lift p m ρ x v) (g l) =
      witt_lift_of_matrix p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1))
      (witt_lift_of_matrix p m v) (witt_substitution_family p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (deform_witt_lift p m ρ x v) (g l) - _)
    abel
  have h_mem_1104 : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ truncation_ideal p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [mem_truncation_ideal_iff]
    intro I' hI'
    have hH := witt_filtration_of_support_degree (m := m) (Γ := Γ) (K := K) hSub (witt_lift_of_matrix p m v)
      (fun l => witt_filtration_matrix_lift hSub v l) (aeval (witt_substitution_family p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [mem_trivial_filtration_iff, relation_weight_eq_index] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have ultrafilter_prime_weight : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have h_loc_15676 : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have h_loc_13464 : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast h_loc_15676
    have h_le_3634 : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v) (witt_polynomial_atlas p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (witt_lift_of_matrix p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v)).restrictScalars K
      with hψ
    have h_loc_5758 : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have h_loc_9084 : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* Pol_101 S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* Pol_101 S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, h_loc_5758]
    rw [witt_polynomial_atlas, show (ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, eval_frobenius_scaling]
    refine ev_eq_of_truncate_eq (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* Pol_101 S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, h_loc_9084]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (deform_witt_lift p m ρ x v) (g l)) := by
      refine truncate_eval_congr _ (fun l' => ?_) _
      rw [truncate_eq_iff_coeff_eq]
      intro i hi
      simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : RelationTerm fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (truncate_eq_iff_coeff_eq (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, h_loc_9084, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (witt_lift_of_matrix p m v l + r l)) Q - map_of_equiv_add_smul p m x v Q ∈ truncation_ideal p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show map_of_equiv_add_smul p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + witt_lift_of_matrix p m v l) Q from rfl,
      eval_frobenius_scaling, eval_frobenius_scaling]
    refine ev_eq_of_truncate_eq (fun l j hj => ?_) Q
    refine (truncate_eq_iff_coeff_eq (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (truncation_ideal p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [truncate_eq_iff_coeff_eq]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (h_mem_1104 l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (mem_truncation_ideal_iff.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)
open PolynomialRelations_6

private theorem sum_coordinate_weights_eq_weight {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Mat_100 fun _ : ι => m + 1) :
    ∑ l, exists_ring_maps_with_nilpotent_images p I l = Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem twice_sum_refinements_le_index {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : Mat_100 fun _ : κ => m + 1) : 2 * ∑ k, exists_ring_maps_with_nilpotent_images p I k ≤ index p m Γ I := by
  rw [sum_coordinate_weights_eq_weight, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem polynomial_system_property_holds : witt_span_bound_of_phase_action := by
  intro special_linear hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [witt_coordinate_evaluation_formula ρ x v A I' I]
  refine atlas_coefficient_bound ρ x v A _ _ _ fun d hd => ⟨⟨witt_substitution_bound hSub hΓ ρ x v A I' I d hd,
    phase_action_substitution hSub ρ x v A I' I d hd⟩, witt_matrix_lift_bound special_linear hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := witt_substitution_bound hSub hΓ ρ x v A I' I d hd
  have h2 := phase_action_substitution hSub ρ x v A I' I d hd
  have h3 := twice_sum_refinements_le_index (p := p) hΓ I
  have h4 := twice_sum_refinements_le_index (p := p) hΓ I'
  rw [sum_coordinate_weights_eq_weight] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => exists_ring_maps_with_nilpotent_images p I a)
  have abv_100 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI abv_100
  generalize k * p ^ m = C at abv_100 ⊢
  omega

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)

private lemma wronskian_space_eq_bot (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (prime_condition_of_integral_matrix : (k : ℝ) < t) :
    wronskian_bounds_of_group_data p K n t k r = ⊥ := by
  have h : (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 t ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff] at h₁
    rw [weight_filtration_1, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := h₁ ha
    have e₂ : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := h₂ ha
    linarith
  rw [wronskian_bounds_of_group_data, h, Submodule.map_bot]

private lemma universal_specialization_constant_coeff (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) P).coeff 0) =
      (witt_vector_mv_polynomial_eval p K x P).coeff 0 := by
  let f : AnalyticCoordinateData K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (witt_vector_mv_polynomial_eval p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, exists_universal_support_polynomial, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem multivariate_polynomial_condition_holds_3 : multivariate_polynomial_condition_17 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x prime_condition_of_integral_matrix hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [wronskian_space_eq_bot p (m + 1) _ (by exact_mod_cast prime_condition_of_integral_matrix), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have blo_104 : (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (complement_jacobian ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := universal_specialization_constant_coeff p m x (complement_jacobian ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ blo_104)

end w_arith.FixedDegree_1

end
