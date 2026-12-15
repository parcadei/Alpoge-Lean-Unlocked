import P.ValuativeRankOneBounds_M81933
import P.MatrixMeasureMulLe_M23272
import P.SmoothDiscriminantChart_M72512

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

namespace exists_auxiliary_matrix

section h_arg_3669
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def FiltrationPairAgreement {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y

private theorem agreement_iff_coeff_eq {R : Type} [CommRing R] {x y : WittVector p R} :
    FiltrationPairAgreement m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]

private theorem FiltrationPairAgreement.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : FiltrationPairAgreement m x y)
    (h' : FiltrationPairAgreement m y z) : FiltrationPairAgreement m x z := Eq.trans h h'

private theorem FiltrationPairAgreement.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : FiltrationPairAgreement m x x')
    (h' : FiltrationPairAgreement m y y') : FiltrationPairAgreement m (x + y) (x' + y') := by
  unfold FiltrationPairAgreement at *
  rw [map_add, map_add, h, h']

private theorem FiltrationPairAgreement.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : FiltrationPairAgreement m x x')
    (h' : FiltrationPairAgreement m y y') : FiltrationPairAgreement m (x * y) (x' * y') := by
  unfold FiltrationPairAgreement at *
  rw [map_mul, map_mul, h, h']

private theorem FiltrationPairAgreement.pol_100 {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, FiltrationPairAgreement m (f a) (g a)) : FiltrationPairAgreement m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold FiltrationPairAgreement at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a

omit [Fact p.Prime] in
private theorem dite_lt_succ_of_le {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]

omit [Fact p.Prime] in
private theorem support_polynomial_top_coeff {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := RelationTerm fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]

private theorem universal_support_polynomial_eval {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : WittCoordinateLift p ι T) (l : ι) :
    FiltrationPairAgreement m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (exists_universal_support_polynomial p _ R l)) (η l) := by
  rw [agreement_iff_coeff_eq]
  intro j hj
  rw [WittVector.map_coeff, support_polynomial_top_coeff, dite_lt_succ_of_le hj]
  exact aeval_X _ _

private theorem eval_eq_of_pair_agreement {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : WittCoordinateLift p ι A} (h : ∀ l, FiltrationPairAgreement m (z l) (z' l)) (Q : Pol_101 R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact agreement_iff_coeff_eq.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)

private theorem map_witt_eval_1 {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : WittCoordinateLift p ι A) (Q : Pol_101 K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl

omit [Fact p.Prime] in
private theorem witt_lift_coeff_sum {ι μ S : Type} [CommRing S]
    (η : WittCoordinateLift p ι (Pol_101 S fun _ : μ => m + 1)) (P : Pol_101 S fun _ : ι => m + 1)
    (I : Mat_100 fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]

end h_arg_3669

section ObservableFiltrationHypotheses
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]

private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (Pol_101 S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * exists_universal_support_polynomial p (fun _ : μ => m + 1) S k

variable (K : Type) [Field K] (κ μ) in
private def change (I' : Mat_100 fun _ : κ => m + 1) (I : Mat_100 fun _ : μ => m + 1) :
    AnalyticCoordinateData K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => exists_universal_support_polynomial p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I

variable {p m}

private theorem eval_change_of_coordinates {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : Mat_100 fun _ : κ => m + 1) (I : Mat_100 fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => exists_universal_support_polynomial p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := map_witt_eval_1 (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => exists_universal_support_polynomial p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : Pol_101 S fun _ : μ => m + 1 => P.coeff I) (eval_eq_of_pair_agreement (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine FiltrationPairAgreement.pol_100 _ fun k => FiltrationPairAgreement.mul ?_ ?_
  · rw [agreement_iff_coeff_eq]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [support_polynomial_top_coeff, dite_lt_succ_of_le hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [agreement_iff_coeff_eq]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [support_polynomial_top_coeff, support_polynomial_top_coeff, dite_lt_succ_of_le hj, dite_lt_succ_of_le hj]
    exact map_X (e : (Pol_101 K fun _ : κ × μ => m + 1) →+* S) _

private theorem matrix_product_eval_row {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : WittCoordinateLift p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : AnalyticCoordinateData K (m + 1) ι) :
    map_of_equiv_add_smul p m x (ν * a) Q = ev S _ (row p m a) (map_of_equiv_add_smul p m x ν Q) := by
  rw [map_of_equiv_add_smul, map_of_equiv_add_smul, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), map_witt_eval_1]
  symm
  apply eval_eq_of_pair_agreement
  intro l
  simp only [map_add, map_sum, map_mul]
  refine FiltrationPairAgreement.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (FiltrationPairAgreement.add ?_ (FiltrationPairAgreement.pol_100 _ fun k => FiltrationPairAgreement.mul ?_ ?_)) ?_
  · rw [agreement_iff_coeff_eq]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [agreement_iff_coeff_eq]; intro j _; simp [WittVector.map_coeff, ev]
  · exact universal_support_polynomial_eval (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          exists_universal_support_polynomial p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl

private theorem translated_map_eq_eval_shift {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : WittCoordinateLift p κ S) (a : Matrix κ μ (WittVector p S)) (Q : AnalyticCoordinateData K (m + 1) κ) :
    map_of_equiv_add_smul p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [map_of_equiv_add_smul, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), map_witt_eval_1]
  symm
  apply eval_eq_of_pair_agreement
  intro l
  simp only [Pi.add_apply, WittCoordinateLift.map, map_add]
  refine FiltrationPairAgreement.add ?_ ?_
  · rw [agreement_iff_coeff_eq]; intro j _; simp [WittVector.map_coeff, ev]
  · exact universal_support_polynomial_eval (row p m a) l

end ObservableFiltrationHypotheses

section h_arg_10786
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def indicator_transform_at_six {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}

private theorem weighted_filtration_mono {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (indicator_transform_at_six (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h

private theorem one_mem_weight_zero {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ indicator_transform_at_six w 0 := by
  rw [indicator_transform_at_six, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp

private theorem weighted_filtration_mul {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    indicator_transform_at_six (K := K) w a * indicator_transform_at_six w c ≤ indicator_transform_at_six w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [indicator_transform_at_six, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, wed_100, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy wed_100)

private theorem variable_mem_weighted_filtration_1 {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ indicator_transform_at_six w n := by
  rw [indicator_transform_at_six, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h

private def GradedWittAction {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (RelationTerm fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (Pol_101 S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private theorem graded_witt_action_sum_1 {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (RelationTerm fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (log_height_add_le_of_finrank_le : ∀ a b, GradedWittAction (p := p) Φ ω γ a → GradedWittAction Φ ω γ b → GradedWittAction Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (Pol_101 S fun _ : μ => m + 1)} (h : ∀ k, GradedWittAction Φ ω γ (f k)) :
    GradedWittAction Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact log_height_add_le_of_finrank_le _ _ (h k) ih

omit [Fact p.Prime] in
private theorem relation_weight_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : Mat_100 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (exists_ring_maps_with_nilpotent_images p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, exists_ring_maps_with_nilpotent_images, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fact p.Prime] in
private theorem index_eq_finsupp_weight {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : Mat_100 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : RelationTerm (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem relation_weight_eq_finsupp_weight {ι : Type} [Finite ι] (b : Mat_100 fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : RelationTerm (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end h_arg_10786

section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem addition_formula_derivatives (hS : CharacteristicPhaseAction) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : Mat_100 fun _ : κ => m + 1) (I : Mat_100 fun _ : μ => m + 1) {b : Mat_100 fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : RelationTerm (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, exists_ring_maps_with_nilpotent_images p b (i, k) : ℕ) : ℤ) - exists_ring_maps_with_nilpotent_images p I' i) +
        ∑ k, c k * (((∑ i, exists_ring_maps_with_nilpotent_images p b (i, k) : ℕ) : ℤ) - exists_ring_maps_with_nilpotent_images p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (Pol_101 K fun _ : κ × μ => m + 1) μ
    (indicator_transform_at_six fun v : RelationTerm (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : RelationTerm (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (weighted_filtration_mono _) (one_mem_weight_zero _) (weighted_filtration_mul _)
  dsimp only at h
  obtain ⟨log_height_add_le_of_finrank_le, hmul, exi_115⟩ := h
  have hη : ∀ i, GradedWittAction (p := p) (m := m)
      (indicator_transform_at_six (K := K) fun v : RelationTerm (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : RelationTerm (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => exists_universal_support_polynomial p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine graded_witt_action_sum_1 (fun a b ha hb => (log_height_add_le_of_finrank_le _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, support_polynomial_top_coeff, dite_lt_succ_of_le hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply variable_mem_weighted_filtration_1
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [support_polynomial_top_coeff, dite_lt_succ_of_le hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert one_mem_weight_zero (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := exi_115 κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := relation_weight_decomposition (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := relation_weight_decomposition (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have spe_100 := relation_weight_decomposition (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have finite_prime_condition_of_max_valuation_diff : (fun v : RelationTerm (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 spe_100
  rw [finite_prime_condition_of_max_valuation_diff] at hbw
  rw [e1, e2, spe_100, ← index_eq_finsupp_weight hΓ, ← index_eq_finsupp_weight hΓ, ← relation_weight_eq_finsupp_weight] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (exists_ring_maps_with_nilpotent_images p b (i, k) : ℤ))]
  linarith

end Main

end exists_auxiliary_matrix

open exists_auxiliary_matrix in
theorem auxiliary_matrix_exists : exists_auxiliary_matrix := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := addition_formula_derivatives hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : RelationTerm (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun com_109 => ?_, by omega⟩
    · have hp := addition_formula_derivatives hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := addition_formula_derivatives hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, exists_ring_maps_with_nilpotent_images p b (i0, k) : ℕ) : ℤ) = exists_ring_maps_with_nilpotent_images p I' i0 := by
        by_contra eva_108
        rcases lt_or_gt_of_ne eva_108 with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := addition_formula_derivatives hS hΓ 0 (fun k => if k = com_109 then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := addition_formula_derivatives hS hΓ 0 (fun k => if k = com_109 then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, exists_ring_maps_with_nilpotent_images p b (i, com_109) : ℕ) : ℤ) = exists_ring_maps_with_nilpotent_images p I com_109 := by
        by_contra eva_108
        rcases lt_or_gt_of_ne eva_108 with h | h <;> nlinarith
      exact_mod_cast this
  · rw [matrix_product_eval_row, witt_lift_coeff_sum]
    exact Finset.sum_congr rfl fun I' _ => by rw [eval_change_of_coordinates]
  · rw [translated_map_eq_eval_shift, witt_lift_coeff_sum]
    exact Finset.sum_congr rfl fun I' _ => by rw [eval_change_of_coordinates]

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses

theorem polynomial_bound_of_prime_matrix : witt_support_weight_bounds → support_weight_lower_bound → is_homogeneous_relation → coeff_mem_of_weight_threshold →
    witt_column_eval_mem_product → phase_action_mv_polynomial_hypothesis := by
  intro hG h_le_1228 h_exists_20 h_arg_8777 hSE special_linear h_loc_6968 h_mem_389 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ h_loc_19980 hB hQ h_arg_1830 hlo_136 h_le_2504 hidx hlo_166
  obtain ⟨G, h1, h2, h3, h4⟩ := hG h_loc_6968 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ h_le_2504 hidx
  rw [h1 ν]
  refine hSE special_linear p m c d K S ι κ η ν w 𝔅 k G hlo_136 ?_ h4
  refine h_arg_8777 h_exists_20 h_mem_389 p m B d K _ ι (coefficient_submodule 𝔅) G h_loc_19980 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine h_le_1228 p m B T K _ ι κ Q (WittCoordinateLift.map C x) (universal_witt_matrix p m S ι κ) a k I ha h_arg_1830 hlo_166 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (coefficient_submodule 𝔅).zero_mem)

end w_arith.FixedDegree_1

end
