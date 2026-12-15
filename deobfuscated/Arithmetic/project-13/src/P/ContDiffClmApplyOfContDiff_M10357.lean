import P.CommonFormallyEtaleHypersurfaceChart_M14641
import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488
import P.BoxParametrizationBot_M08473
import P.ExistsUniformTraceBound_M44118
import Q.ArithmeticAction_M31110

section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData GrowthDualityHypotheses)

def DifferentialGenericPoint {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : ProjectiveImageCriterion γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (eval_nested_mv_polynomial c T 𝓜.dl) ∧ eval_polynomial_mv_polynomial c T Θ 𝓜.W = 0 ∧ ∀ f, eval_nested_mv_polynomial c T 𝓜.dl * v f =
        eval_polynomial_mv_polynomial c T Θ (𝓜.el f)

def support_coeff_mem_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : MultivariatePolynomial_2.Mri_100 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, MultivariatePolynomial_2.witt_coefficient_condition Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ weighted_polynomial_submodule_1 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (exists_ring_maps_with_nilpotent_images p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i)).coeff j ∈ weighted_polynomial_submodule_1 p _ S 1 t

def intermediate_field_integrality_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → MonicPlaneModel n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ MonicPlaneModel n θ' θ

def mv_polynomial_degree_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : AnalyticCoordinateData K n ζ), 0 < n → R ∈ weight_filtration_1 p _ K 1 k → ∃ R' : AnalyticCoordinateData K n (Option ζ),
      R' ∈ weighted_polynomial_subspace p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : WittCoordinateLift p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def polynomial_degree_of_growth_duality : Prop := GrowthDualityHypotheses → mv_polynomial_degree_condition_3

end w_arith.V.local_taylor_congruence

end

end

section

noncomputable section
namespace w_arith.V.local_taylor_congruence.PolynomialWeights
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section weights

def relation_term_weight_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : RelationTerm dep) : ℤ := (p : ℤ) ^ v.1.2

theorem weight_const_mul_2 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem multi_index_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    0 ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [relation_term_weight_2, nsmul_eq_mul]; positivity

theorem one_le_weight_of_ne_zero {ι : Type} {dep : ι → ℕ} {a : Mat_100 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have wed_100 := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • relation_term_weight_2 p w := fun w _ => by
    simp only [relation_term_weight_2, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [relation_term_weight_2, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 wed_100
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem scaled_weight_eq_weights {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (relation_term_weight_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [support_partial_degree_add, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound, relation_term_weight_2, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem multi_index_weight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mat_100 fun _ : ι => n} {c : ℕ}
    (h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c) : Finsupp.weight (relation_term_weight_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := scaled_weight_eq_weights (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (relation_term_weight_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem rank_le_of_weight_bound {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mat_100 fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (relation_term_weight_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c := by
  have h1 := scaled_weight_eq_weights (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (relation_term_weight_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem mem_weight_filtration_of_le_1 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : AnalyticCoordinateData K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ weight_filtration_1 p _ K 1 c :=
  mem_iff_support_weight_le.2 fun a ha => rank_le_of_weight_bound hn ((MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hf a ha).trans hx)

end weights

section ring_filtration_of_submodules
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def ring_filtration_of_submodules : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem weighted_filtration_monotone_1 : Monotone (ring_filtration_of_submodules K wz ws).F := by
  intro x y hxy f hf b
  exact MultivariatePolynomial_2.monotone_weight_filtration wz (sub_le_sub_right hxy _) (hf b)

theorem constant_mem_filtration {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (ring_filtration_of_submodules K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem variable_mem_weight_filtration_of_add_eq_zero (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (ring_filtration_of_submodules K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).one
  · exact zero_mem _

end ring_filtration_of_submodules

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem eval_map_const {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : WittCoordinateLift p ι B)
    (R : Pol_101 K dep) : ev K dep (WittCoordinateLift.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := map_coordinate_eval (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem monomial_fixed_by_truncation {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : Mat_100 dep) :
    ev K dep (exists_universal_support_polynomial p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := eval_elimination_coordinate (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem universal_polynomial_coeff {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : WittCoordinateLift p ι B)
    (R : Pol_101 K dep) (I : Mat_100 dep) :
    (ev K dep (WittCoordinateLift.map (C : B →+* Pol_101 B dep) x + exists_universal_support_polynomial p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [exists_eval_sub_eq_sum (WittCoordinateLift.map C x) (exists_universal_support_polynomial p dep B) R (s := insert I (eventually_distance_bound_of_rationality p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [eval_map_const, monomial_fixed_by_truncation, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ blo_104
    rw [eval_map_const, monomial_fixed_by_truncation, coeff_C_mul, coeff_monomial, if_neg blo_104, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem witt_coefficient_condition_of_variables {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : RelationTerm dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (exists_universal_support_polynomial p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (exists_universal_support_polynomial p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (exists_universal_support_polynomial p dep R l).coeff j = 0 := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact zero_mem _

theorem eval_monomial_mem_weight_filtration {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : MultivariatePolynomial_2.Mri_100 S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittCoordinateLift p ι S} {γ : ℤ}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition Φ γ (n - 1) (z l))
    (a : Mat_100 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (relation_term_weight_2 p) a) := by
  unfold ev
  refine Φ.aeval_mem_complexity_filtration hm hK (fun v => γ * relation_term_weight_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_const_mul_2]

end taylor

end w_arith.V.local_taylor_congruence.PolynomialWeights

end

end

section

noncomputable section
namespace w_arith.V.local_taylor_congruence
namespace intermediate_field_integrality_condition

open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem plane_model_iff_truncate_eq {n : ℕ} {a b : WittVector p A} :
    MonicPlaneModel n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem witt_congruence_preserved_by_eval (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : MonicPlaneModel m a b) :
    MonicPlaneModel m (f.eval a) (f.eval b) := by
  rw [plane_model_iff_truncate_eq] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem iterate_verschiebung_add (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]

theorem iterate_frobenius_coeff_zero_1 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

theorem exists_witt_eval_correction (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, iterate_verschiebung_add, iterate_verschiebung_add,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def con_101 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem monic_plane_model_lift_succ [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : MonicPlaneModel j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    MonicPlaneModel (j + 1) (g.eval (con_101 g j θ)) 0 ∧ MonicPlaneModel j (con_101 g j θ) θ := by
  have h_loc_23187 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := exists_witt_eval_correction g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h_loc_23187
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [con_101, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, iterate_frobenius_coeff_zero_1,
            iterate_frobenius_coeff_zero_1,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : MonicPlaneModel j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [plane_model_iff_truncate_eq] at hz ⊢
    rw [con_101, map_add, hz, map_zero, add_zero]

def iterated_finite_family_bound (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => con_101 g (n + k) (iterated_finite_family_bound g n θ k)

theorem monic_plane_model_iterated_lift [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : MonicPlaneModel n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    MonicPlaneModel (n + k) (g.eval (iterated_finite_family_bound g n θ k)) 0 ∧ MonicPlaneModel n (iterated_finite_family_bound g n θ k) θ ∧
      ((Polynomial.derivative g).eval (iterated_finite_family_bound g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := monic_plane_model_lift_succ g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact witt_congruence_preserved_by_eval (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem witt_hensel_improvement [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : MonicPlaneModel n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (exists_compatible_local_transform : k ≤ l) : MonicPlaneModel (n + k) (iterated_finite_family_bound g n θ l) (iterated_finite_family_bound g n θ k) := by
  induction l, exists_compatible_local_transform using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l exists_compatible_local_transform ih =>
    have s := (monic_plane_model_lift_succ g (j := n + l) (by omega) (monic_plane_model_iterated_lift g hn h0 hu l).1
      ((monic_plane_model_iterated_lift g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem local_taylor_congruence_1 : w_arith.V.local_taylor_congruence.intermediate_field_integrality_condition := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (iterated_finite_family_bound g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, MonicPlaneModel (m + 1) (WittVector.mk p fun i => (iterated_finite_family_bound g n θ (i + 1)).coeff i)
        (iterated_finite_family_bound g n θ (m + 1)) :=
      fun m i hi => ((witt_hensel_improvement g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [witt_congruence_preserved_by_eval g (hθ i) i (Nat.lt_succ_self i), (monic_plane_model_iterated_lift g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (monic_plane_model_iterated_lift g hn h0 hu (i + 1)).2.1 i hi

end intermediate_field_integrality_condition
end w_arith.V.local_taylor_congruence

end

end

section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData GrowthDualityHypotheses chart_good_locus)

theorem polynomial_identity_holds_2 : polynomial_degree_of_growth_duality := by
  intro growth_duality_hypotheses_of_size_bounds p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', exists_weighted_homogeneous_monic_relation, -, exi_115⟩ := (growth_duality_hypotheses_of_size_bounds p K n).2.2.2.2 k R hn hR
  refine ⟨R', exists_weighted_homogeneous_monic_relation, ?_⟩
  let u : WittCoordinateLift p (Option ζ) (AnalyticCoordinateData K n (Option ζ)) := exists_universal_support_polynomial p (fun _ : Option ζ => n) K
  let Y : WittCoordinateLift p ζ (AnalyticCoordinateData K n (Option ζ)) := fun w => u (some w)
  let x' : WittCoordinateLift p (Option ζ) (AnalyticCoordinateData K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : RelationTerm fun _ : Option ζ => n) := by
    simp [u, exists_universal_support_polynomial, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (AnalyticCoordinateData K n (Option ζ))) :=
      ((algebraMap (AnalyticCoordinateData K n (Option ζ)) (FractionRing (AnalyticCoordinateData K n (Option ζ)))).comp
        (algebraMap K (AnalyticCoordinateData K n (Option ζ)))).toAlgebra
    let φ : AnalyticCoordinateData K n (Option ζ) →ₐ[K] FractionRing (AnalyticCoordinateData K n (Option ζ)) :=
      { algebraMap (AnalyticCoordinateData K n (Option ζ)) (FractionRing (AnalyticCoordinateData K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (AnalyticCoordinateData K n (Option ζ)) (FractionRing (AnalyticCoordinateData K n (Option ζ))) h
    have e0 :
        (WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x'
        (some w) =
        WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) x' none *
          WittCoordinateLift.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) (x' none) *
          WittVector.map (φ : AnalyticCoordinateData K n (Option ζ) →+* FractionRing (AnalyticCoordinateData K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [map_coordinate_eval, exi_115 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, map_coordinate_eval]
  intro S _ _ x y
  let z : WittCoordinateLift p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_eval_universal_witt (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [map_coordinate_eval, map_mul, map_pow, map_pow, map_coordinate_eval] at h1
  have e1 : ev K _ (WittCoordinateLift.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : AnalyticCoordinateData K n (Option ζ) →ₐ[K] S => f R') (ev_eq_of_truncate_eq fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (WittCoordinateLift.map (ψ : AnalyticCoordinateData K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : AnalyticCoordinateData K n ζ →ₐ[K] S => f R) (ev_eq_of_truncate_eq fun w => hu (some w))
  have spe_100 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_variable z _
  rw [e1, e2, spe_100] at h1
  exact h1

end w_arith.V.local_taylor_congruence

end

end
