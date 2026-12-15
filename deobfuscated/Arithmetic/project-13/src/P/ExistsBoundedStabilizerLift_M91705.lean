import P.ValuativeRankOneBounds_M81933
import P.MapCoordinateEval_M03253
import P.ExistsChartForParameterFiber_M12801

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace shifted_hom_congruence_condition

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def tower_relation_index {ι : Type} (l : ι) (v : RelationTerm fun _ : Fin 1 => m + 1) : RelationTerm fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩

lemma fin_coordinate_injective {ι : Type} (l : ι) : Function.Injective (tower_relation_index (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'

def exists_bounded_stabilizer_lift {ι : Type} (l : ι) (b : Mat_100 fun _ : ι => m + 1) : Mat_100 fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (tower_relation_index l) b (fin_coordinate_injective l).injOn

def shift_exponent_at {ι : Type} [DecidableEq ι] (l : ι) (b : Mat_100 fun _ : ι => m + 1) :
    Mat_100 fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l

def relation_term_degree_1 {ι : Type} [DecidableEq ι] (l : ι) (v : RelationTerm fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2

def single_coordinate_data {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : Mat_100 fun _ : ι => m + 1)
    (Q : AnalyticCoordinateData K (m + 1) ι) : AnalyticCoordinateData K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => shift_exponent_at l b = α), monomial (exists_bounded_stabilizer_lift l b) (Q.coeff b)

lemma lift_add_shift_eq {ι : Type} [DecidableEq ι] (l : ι)
    (b : Mat_100 fun _ : ι => m + 1) : Finsupp.mapDomain (tower_relation_index l) (exists_bounded_stabilizer_lift l b) + shift_exponent_at l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases wed_100 : v.1.1 = l
  · rw [shift_exponent_at, Finsupp.filter_apply]
    simp only [ne_eq, wed_100, not_true_eq_false, ↓reduceIte, add_zero]
    let w : RelationTerm fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : tower_relation_index l w = v := Subtype.ext (Prod.ext wed_100.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (fin_coordinate_injective l), exists_bounded_stabilizer_lift,
        Finsupp.comapDomain_apply]
  · rw [shift_exponent_at, Finsupp.filter_apply]
    simp only [ne_eq, wed_100, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact wed_100 rfl

omit [Fact p.Prime] in
lemma refinement_add {ι : Type} [DecidableEq ι] (a b : Mat_100 fun _ : ι => m + 1) (i : ι) :
    exists_ring_maps_with_nilpotent_images p (a + b) i = exists_ring_maps_with_nilpotent_images p a i + exists_ring_maps_with_nilpotent_images p b i := by
  unfold exists_ring_maps_with_nilpotent_images
  exact map_add _ a b

omit [Fact p.Prime] in
lemma single_refinement_apply {ι : Type} [DecidableEq ι] (l : ι)
    (I : Mat_100 fun _ : Fin 1 => m + 1) (i : ι) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.mapDomain (tower_relation_index l) I) i = if i = l then exists_ring_maps_with_nilpotent_images p I 0 else 0 := by
  unfold exists_ring_maps_with_nilpotent_images
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [tower_relation_index, Subsingleton.elim v.1.1 0]
      · simp [tower_relation_index, h, Ne.symm h]
    · simp
    · simp

omit [Fact p.Prime] in
lemma shift_weight_self_zero {ι : Type} [DecidableEq ι] (l : ι) (b : Mat_100 fun _ : ι => m + 1) :
    exists_ring_maps_with_nilpotent_images p (shift_exponent_at l b) l = 0 := by
  unfold exists_ring_maps_with_nilpotent_images
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v wed_100 => ?_
  rw [shift_exponent_at, Finsupp.support_filter, Finset.mem_filter] at wed_100
  simp [wed_100.2]

omit [Fact p.Prime] in
lemma shift_weight_of_ne {ι : Type} [DecidableEq ι] (l : ι) (b : Mat_100 fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : exists_ring_maps_with_nilpotent_images p (shift_exponent_at l b) i = exists_ring_maps_with_nilpotent_images p b i := by
  have h := congrArg (fun a => exists_ring_maps_with_nilpotent_images p a i) (lift_add_shift_eq l b)
  simp only [refinement_add, single_refinement_apply, hi, ↓reduceIte, zero_add] at h
  exact h

lemma weight_zero_of_support_eq_zero {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v wed_100 => by rw [h v wed_100, smul_zero]

omit [Fact p.Prime] in
lemma coordinate_zero_of_support {ι : Type} [DecidableEq ι] (a : Mat_100 fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : exists_ring_maps_with_nilpotent_images p a i = 0 := by
  unfold exists_ring_maps_with_nilpotent_images
  exact weight_zero_of_support_eq_zero _ _ fun v wed_100 => if_neg (h v wed_100)

lemma eq_zero_of_weights_zero {ι : Type} [DecidableEq ι] (a : Mat_100 fun _ : ι => m + 1)
    (h : ∀ i, exists_ring_maps_with_nilpotent_images p a i = 0) : a = 0 := by
  ext v
  have h1 := mv_polynomial_criterion_2.term_le_fibre_bound (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma exponent_weight_add {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : Mat_100 fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    exists_ring_maps_with_nilpotent_images p r = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p q := by
  obtain ⟨b, hb, h⟩ := exists_support_of_derivative_support ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h

lemma exponent_eq_zero_of_weight_zero {K ι : Type} [Field K] [DecidableEq ι]
    {q r : Mat_100 fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : exists_ring_maps_with_nilpotent_images p r i = 0) (v : RelationTerm fun _ : ι => m + 1) (wed_100 : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (exponent_weight_add ha) i
  simp only [Pi.add_apply] at h
  have hq : exists_ring_maps_with_nilpotent_images p q v.1.1 = 0 := by rw [wed_100]; omega
  have h1 := mv_polynomial_criterion_2.term_le_fibre_bound (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma tower_weight_of_ne {ι : Type} [DecidableEq ι] (l : ι)
    (r : Mat_100 fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.mapDomain (tower_relation_index l) r) i = 0 := by
  refine coordinate_zero_of_support _ _ fun v wed_100 => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support wed_100)
  exact fun h => hi (h ▸ rfl)

lemma shift_exponent_weight_eq_zero {ι : Type} [DecidableEq ι] (l : ι) (b : Mat_100 fun _ : ι => m + 1) :
    exists_ring_maps_with_nilpotent_images p (shift_exponent_at l b) l = 0 := by
  refine coordinate_zero_of_support _ _ fun v wed_100 => ?_
  unfold shift_exponent_at at wed_100
  rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
  exact wed_100.2

lemma shift_preserves_other_weights {ι : Type} [DecidableEq ι] (l : ι) (b : Mat_100 fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : exists_ring_maps_with_nilpotent_images p (shift_exponent_at l b) i = exists_ring_maps_with_nilpotent_images p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : RelationTerm (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : exists_ring_maps_with_nilpotent_images p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine coordinate_zero_of_support _ _ fun v wed_100 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
    intro h
    exact wed_100.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold exists_ring_maps_with_nilpotent_images at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl

omit [Fact p.Prime] in
lemma relation_term_weight_formula_2 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : Mat_100 fun _ : ι => m + 1) :
    Finsupp.weight (relation_term_degree_1 (p := p) l) f = ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p f i := by
  rw [mv_polynomial_criterion_2.relation_weight_eq]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [relation_term_degree_1, h]

lemma shifted_weight_comparison {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : Mat_100 fun _ : ι => m + 1)
    (hα : Finsupp.weight (relation_term_degree_1 (p := p) l) b ≤ Finsupp.weight (relation_term_degree_1 (p := p) l) α)
    (h_integrable_19 : ∀ v : RelationTerm (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (shift_exponent_at l b) (1 : K)) = C (if shift_exponent_at l b = α then 1 else 0) := by
  have h_loc_24200 : exists_ring_maps_with_nilpotent_images p α l = 0 := coordinate_zero_of_support _ _ fun v wed_100 h => (Finsupp.mem_support_iff.mp wed_100) (h_integrable_19 v h)
  have house_zero_2 : ∀ a ∈ (D p K α (monomial (shift_exponent_at l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := exponent_weight_add ha
    have hl : exists_ring_maps_with_nilpotent_images p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, shift_exponent_weight_eq_zero] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p (shift_exponent_at l b) i =
        ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p a i + ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p (shift_exponent_at l b) i = ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p b i :=
      Finset.sum_congr rfl fun i hi => shift_preserves_other_weights l b (Finset.ne_of_mem_erase hi)
    rw [relation_term_weight_formula_2, relation_term_weight_formula_2] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p a i = 0 := by omega
    refine eq_zero_of_weights_zero (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, constant_coeff_atlas_polynomial, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra eva_108
    exact hn (house_zero_2 n (mem_support_iff.mpr eva_108))

lemma shift_rename_tower {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : WittCoordinateLift p ι S) (g : AnalyticCoordinateData K (m + 1) (Fin 1)) :
    shift p m x (rename (tower_relation_index l) g) = rename (tower_relation_index l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : RelationTerm (fun _ : Fin 1 => m + 1) =>
      (((WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        exists_universal_support_polynomial p (fun _ : Fin 1 => m + 1) S : WittCoordinateLift p (Fin 1) (Pol_101 S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (tower_relation_index (m := m) l) : Pol_101 S (fun _ : Fin 1 => m + 1) →ₐ[S] Pol_101 S fun _ : ι =>
        m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* Pol_101 S fun _ : ι => m + 1) (x l) +
      exists_universal_support_polynomial p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (tower_relation_index l) ((WittVector.map (C : S →+* Pol_101 S fun _ : Fin 1 => m + 1) (x l) +
      exists_universal_support_polynomial p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (tower_relation_index (m := m) l) : Pol_101 S (fun _ : Fin 1 => m + 1) →ₐ[S] Pol_101 S fun _ : ι => m + 1) :
      Pol_101 S (fun _ : Fin 1 => m + 1) →+* Pol_101 S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* Pol_101 S fun _ : Fin 1 => m + 1) (x l) +
      exists_universal_support_polynomial p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp

lemma eval_derivative_rename_tower {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : WittCoordinateLift p ι S) (g : AnalyticCoordinateData K (m + 1) (Fin 1)) (I : Mat_100 fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (tower_relation_index l) I) (rename (tower_relation_index l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← mv_polynomial_criterion_2.fourier_coeff_translate, ← mv_polynomial_criterion_2.fourier_coeff_translate, shift_rename_tower,
    coeff_rename_mapDomain _ (fin_coordinate_injective l)]

lemma tower_weight_comparison {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : WittCoordinateLift p ι S) (α b : Mat_100 fun _ : ι => m + 1)
    (hα : Finsupp.weight (relation_term_degree_1 (p := p) l) b ≤ Finsupp.weight (relation_term_degree_1 (p := p) l) α)
    (h_integrable_19 : ∀ v : RelationTerm (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : Mat_100 fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (tower_relation_index l) I + α) (monomial b c)) =
      if shift_exponent_at l b = α then ev K _ (fun _ => x l) (D p K I (monomial (exists_bounded_stabilizer_lift l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (tower_relation_index l) (exists_bounded_stabilizer_lift l b)) c * monomial (shift_exponent_at l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, lift_add_shift_eq]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (tower_relation_index l) I + α),
      q ≠ (Finsupp.mapDomain (tower_relation_index l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (tower_relation_index l) (exists_bounded_stabilizer_lift l b)) c) *
          D p K q.2 (monomial (shift_exponent_at l b) (1 : K)) = 0 := by
    intro q hq eva_108
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply eva_108
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases wed_100 : v.1.1 = l
      · have h3 := exponent_eq_zero_of_weight_zero h2 (shift_exponent_weight_eq_zero l b) v wed_100
        have h4 := h_integrable_19 v wed_100
        simp only
        omega
      · have h3 := exponent_eq_zero_of_weight_zero h1 (tower_weight_of_ne l (exists_bounded_stabilizer_lift l b) (Ne.symm
          (Ne.symm wed_100))) v rfl
        have h4 : Finsupp.mapDomain (tower_relation_index l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => wed_100 ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (tower_relation_index l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (tower_relation_index l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (tower_relation_index l) (exists_bounded_stabilizer_lift l b)) c =
      rename (tower_relation_index l) (monomial (exists_bounded_stabilizer_lift l b) c) := (rename_monomial _ _ _).symm
  rw [hb, derivative_mul_antidiagonal, Finset.sum_eq_single (Finsupp.mapDomain (tower_relation_index l) I, α) hq
      (fun h => absurd hmem h)]
  rw [shifted_weight_comparison l α b hα h_integrable_19, map_mul, hr, eval_derivative_rename_tower]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]

lemma coefficient_weight_bound {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData K (m + 1) ι) (α : Mat_100 fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (relation_term_degree_1 (p := p) l) b ≤
      Finsupp.weight (relation_term_degree_1 (p := p) l) α)
          (h_integrable_19 : ∀ v : RelationTerm (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : Mat_100 fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (single_coordinate_data l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (tower_relation_index l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [single_coordinate_data, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (tower_weight_comparison l x α b (hα b hb) h_integrable_19 I _).symm

lemma shifted_coefficient_ne_zero {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : AnalyticCoordinateData K (m + 1) ι) {b : Mat_100 fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    single_coordinate_data l (shift_exponent_at l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : AnalyticCoordinateData K (m + 1) (Fin 1) => P.coeff (exists_bounded_stabilizer_lift l b)) h
  simp only [single_coordinate_data, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' eva_108
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ eva_108
    rw [Finset.mem_filter] at hb'
    rw [← lift_add_shift_eq l b', ← lift_add_shift_eq l b, hr, hb'.2]
  · intro admissible_forms_criterion
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => shift_exponent_at l b' = shift_exponent_at l b)) admissible_forms_criterion

omit [Fact p.Prime] in
lemma coefficient_support_degree_le {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : Mat_100 fun _ : ι => m + 1)
    (Q : AnalyticCoordinateData K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, exists_ring_maps_with_nilpotent_images p a i ≤ d * p ^ m) :
    ∀ a ∈ (single_coordinate_data l α Q).support, exists_ring_maps_with_nilpotent_images p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [single_coordinate_data] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have h_loc_24222 := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => exists_ring_maps_with_nilpotent_images p a l) (lift_add_shift_eq l b)
  simp only [refinement_add, single_refinement_apply, ↓reduceIte] at h
  have := hd b h_loc_24222 l
  omega

lemma tower_degree_bound {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : Mat_100 fun _ : Fin 1 => m + 1) (b : Mat_100 fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, exists_ring_maps_with_nilpotent_images p b i ≤ d * p ^ m) :
    finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) (Finsupp.mapDomain (tower_relation_index l) I + shift_exponent_at l b) ≤
      finrank_adjoin_le_card_of_galois_labels p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [w_arith.V.CoprimeSumHypotheses.mv_polynomial_criterion_2.adjoint_weight_one_eq_sum, w_arith.V.CoprimeSumHypotheses.mv_polynomial_criterion_2.adjoint_weight_one_eq_sum, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, exists_ring_maps_with_nilpotent_images p (Finsupp.mapDomain (tower_relation_index l) I + shift_exponent_at l b) i =
      exists_ring_maps_with_nilpotent_images p I 0 + ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p b i := by
    rw [← Finset.add_sum_erase _ _ hl, refinement_add, single_refinement_apply, shift_weight_self_zero]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [refinement_add, single_refinement_apply, shift_weight_of_ne l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, exists_ring_maps_with_nilpotent_images p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith

end shifted_hom_congruence_condition

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

namespace polynomial_evaluation_condition_32

theorem sum_valuation_refinement_eq_weight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : Mat_100 dep) :
    ∑ l, exists_ring_maps_with_nilpotent_images p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem map_ne_zero_and_degree_eq {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Mat_100 fun _ : ι => m + 1) : finrank_adjoin_le_card_of_galois_labels p 1 b = ((∑ l, exists_ring_maps_with_nilpotent_images p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_valuation_refinement_eq_weight]
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end polynomial_evaluation_condition_32

theorem polynomial_evaluation_condition_holds_1 : polynomial_evaluation_condition_32 := by
  intro p _ m K ι _ _ _ P d h
  rw [weight_filtration_1, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show finrank_adjoin_le_card_of_galois_labels p 1 b ≤ d
  rw [polynomial_evaluation_condition_32.map_ne_zero_and_degree_eq, div_le_iff₀ hp]
  exact_mod_cast h b hb

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102.Pri_101.PolynomialElimination_2

namespace normalized_index_sum

private theorem relation_weight_eq {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (b : Mat_100 dep) :
    ∑ l, exists_ring_maps_with_nilpotent_images p b l = Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) b := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end normalized_index_sum

open normalized_index_sum in
theorem index_sum_normalized : normalized_index_sum := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [relation_weight_eq]
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
      one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses

theorem polynomial_exponent_bound_mono : polynomial_exponent_bound_mono_1 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, complex_function_pairing⟩ := hQ
  refine ⟨R, mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hR a ha).trans (by exact_mod_cast hk), complex_function_pairing⟩

end w_arith.FixedDegree_1

end
