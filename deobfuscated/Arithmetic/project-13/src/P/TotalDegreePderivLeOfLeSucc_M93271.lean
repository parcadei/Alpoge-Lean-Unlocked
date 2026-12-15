import P.ExistsChartForParameterFiber_M12801

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace polynomial_change_of_variables

variable {p : ℕ}

private def witt_bounded_submodule (m : ℕ) (κ K : Type) [Field K] {S η : Type} [CommRing S] [Algebra K S]
    (w : η → WittVector p S) (B α : ℝ) : Submodule K (Pol_101 S fun _ : κ => m + 1) where
  carrier := {f | ∀ I : Mat_100 fun _ : κ => m + 1,
    f.coeff I ∈ witt_evaluation_submodule p K (m + 1) w (α + B * (I.degree : ℝ))}
  add_mem' := fun ha hb I => by rw [AddMonoidAlgebra.coeff_add]; exact Submodule.add_mem _
                                  (ha I) (hb I)
  zero_mem' := fun I => by rw [AddMonoidAlgebra.coeff_zero]; exact Submodule.zero_mem _
  smul_mem' := fun a f hf I => by rw [MvPolynomial.coeff_smul]; exact Submodule.smul_mem _ a (hf I)

section Slope
variable {m : ℕ} {κ K S η : Type} [Field K] [CommRing S] [Algebra K S] {w : η → WittVector p S}

private theorem witt_coefficient_membership {B α : ℝ} {f : Pol_101 S fun _ : κ => m + 1} :
    f ∈ witt_bounded_submodule m κ K w B α ↔
      ∀ I : Mat_100 fun _ : κ => m + 1, f.coeff I ∈ witt_evaluation_submodule p K (m + 1) w (α + B * (I.degree : ℝ)) :=
  Iff.rfl

private theorem witt_bounded_submodule_mono (hmono : Monotone (witt_evaluation_submodule p K (m + 1) w)) {B α α' : ℝ}
    (h : α ≤ α') {f : Pol_101 S fun _ : κ => m + 1} (hf : f ∈ witt_bounded_submodule m κ K w B α) :
    f ∈ witt_bounded_submodule m κ K w B α' := by
  rw [witt_coefficient_membership] at hf ⊢
  exact fun I => hmono (by linarith) (hf I)

private theorem bounded_witt_product
    (hmul : ∀ a b y z, y ∈ witt_evaluation_submodule p K (m + 1) w a → z ∈ witt_evaluation_submodule p K (m + 1) w b →
      y * z ∈ witt_evaluation_submodule p K (m + 1) w (a + b))
    {B α β : ℝ} {f f' : Pol_101 S fun _ : κ => m + 1} (hf : f ∈ witt_bounded_submodule m κ K w B α)
    (hf' : f' ∈ witt_bounded_submodule m κ K w B β) : f * f' ∈ witt_bounded_submodule m κ K w B (α + β) := by
  classical
  rw [witt_coefficient_membership] at hf hf' ⊢
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h := hmul _ _ _ _ (hf q.1) (hf' q.2)
  have he : α + B * (q.1.degree : ℝ) + (β + B * (q.2.degree : ℝ)) =
      α + β + B * (I.degree : ℝ) := by
    rw [← hq, map_add]; push_cast; ring
  rwa [he] at h

private theorem constant_mem_witt_bounded {B α : ℝ} {s : S} (hs : s ∈ witt_evaluation_submodule p K (m + 1) w α) :
    (C s : Pol_101 S fun _ : κ => m + 1) ∈ witt_bounded_submodule m κ K w B α := by
  classical
  rw [witt_coefficient_membership]
  intro I
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hs
  · exact Submodule.zero_mem _

private theorem one_mem_witt_bounded_submodule (bounded_field_representation_one : (1 : S) ∈ witt_evaluation_submodule p K (m + 1) w 0) (B : ℝ) :
    (1 : Pol_101 S fun _ : κ => m + 1) ∈ witt_bounded_submodule m κ K w B 0 := by
  rw [← C_1]; exact constant_mem_witt_bounded bounded_field_representation_one

private theorem mem_witt_bounded_submodule_neg (bounded_field_representation_one : (1 : S) ∈ witt_evaluation_submodule p K (m + 1) w 0) (B : ℝ)
    (v : RelationTerm fun _ : κ => m + 1) : (X v : Pol_101 S fun _ : κ => m + 1) ∈ witt_bounded_submodule m κ K w B (-B) := by
  classical
  rw [witt_coefficient_membership]
  intro I
  rw [coeff_X]
  split_ifs with h
  · subst h; simpa using bounded_field_representation_one
  · exact Submodule.zero_mem _

private theorem witt_bounded_submodule_mul (bounded_field_representation_one : (1 : S) ∈ witt_evaluation_submodule p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ witt_evaluation_submodule p K (m + 1) w a → z ∈ witt_evaluation_submodule p K (m + 1) w b →
      y * z ∈ witt_evaluation_submodule p K (m + 1) w (a + b))
    {B α : ℝ} {f : Pol_101 S fun _ : κ => m + 1} (hf : f ∈ witt_bounded_submodule m κ K w B α) (n : ℕ) :
    f ^ n ∈ witt_bounded_submodule m κ K w B (n * α) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact one_mem_witt_bounded_submodule bounded_field_representation_one B
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
    rw [e]
    exact bounded_witt_product hmul ih hf

private theorem sum_mem_witt_bounded_submodule (bounded_field_representation_one : (1 : S) ∈ witt_evaluation_submodule p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ witt_evaluation_submodule p K (m + 1) w a → z ∈ witt_evaluation_submodule p K (m + 1) w b →
      y * z ∈ witt_evaluation_submodule p K (m + 1) w (a + b))
    {B : ℝ} {ι : Type} (s : Finset ι) (f : ι → Pol_101 S fun _ : κ => m + 1) (α : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ witt_bounded_submodule m κ K w B (α i)) :
    ∏ i ∈ s, f i ∈ witt_bounded_submodule m κ K w B (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_mem_witt_bounded_submodule bounded_field_representation_one B
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact bounded_witt_product hmul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem witt_evaluation_product_bound (hmono : Monotone (witt_evaluation_submodule p K (m + 1) w))
    (bounded_field_representation_one : (1 : S) ∈ witt_evaluation_submodule p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ witt_evaluation_submodule p K (m + 1) w a → z ∈ witt_evaluation_submodule p K (m + 1) w b →
      y * z ∈ witt_evaluation_submodule p K (m + 1) w (a + b))
    {A ι : Type} [CommRing A] (h : A →+* Pol_101 S fun _ : κ => m + 1) (v : ι → Pol_101 S fun _ : κ => m + 1)
    (P : MvPolynomial ι A) {B γ β δ : ℝ}
    (hP : ∀ a, h (P.coeff a) ∈ witt_bounded_submodule m κ K w B (γ * (a.degree : ℝ)))
    (wed_100 : ∀ i, v i ∈ witt_bounded_submodule m κ K w B β) (hδ : ∀ a ∈ P.support, (γ + β) * (a.degree : ℝ) ≤ δ) :
    eval₂ h v P ∈ witt_bounded_submodule m κ K w B δ := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h1 := sum_mem_witt_bounded_submodule bounded_field_representation_one hmul a.support (fun i => v i ^ a i) (fun i => (a i : ℝ) * β)
    fun i _ => witt_bounded_submodule_mul bounded_field_representation_one hmul (wed_100 i) (a i)
  have h2 := bounded_witt_product hmul (hP a) h1
  refine witt_bounded_submodule_mono hmono ?_ h2
  have e : γ * (a.degree : ℝ) + ∑ i ∈ a.support, (a i : ℝ) * β = (γ + β) * (a.degree : ℝ) := by
    rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]; ring
  rw [e]; exact hδ a ha

private theorem witt_bound_shift_of_constant_coeff_zero (hmono : Monotone (witt_evaluation_submodule p K (m + 1) w)) {B α : ℝ}
    (hα : 0 ≤ α) {f : Pol_101 S fun _ : κ => m + 1} (hf : f ∈ witt_bounded_submodule m κ K w B α)
    (h0 : constantCoeff f = 0) : f ∈ witt_bounded_submodule m κ K w (B + α) 0 := by
  rw [witt_coefficient_membership] at hf ⊢
  intro I
  by_cases hI : I = 0
  · subst hI
    have hc : f.coeff 0 = 0 := by rw [← constantCoeff_eq]; exact h0
    rw [hc]; exact Submodule.zero_mem _
  · have h1 : (1 : ℝ) ≤ I.degree := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff I).1 hI)
    refine hmono ?_ (hf I)
    nlinarith
end Slope

private theorem total_degree_pderiv_le_of_le_succ {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

private theorem total_degree_complement_jacobian_le {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) {k : ℕ} (hρ : ∀ i, (ρ i).totalDegree ≤ k) :
    (complement_jacobian ρ).totalDegree ≤ card ν * k := by
  rw [complement_jacobian, Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have height_bound_prod : (∏ i, (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) (π i) i).totalDegree ≤
      card ν * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => (total_degree_pderiv_le_of_le_succ _ _).trans (hρ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private theorem twice_degree_le_index [Fact p.Prime] {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : Mat_100 fun _ : κ => m + 1) : 2 * I.degree ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  have hp1 : 1 ≤ p ^ v.1.2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h2 : 2 ≤ p ^ v.1.2 * (Γ - 2 * v.1.2) :=
    le_trans (by omega) (Nat.mul_le_mul hp1 (le_refl (Γ - 2 * v.1.2)))
  rw [smul_eq_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

private theorem pow_support_degree_ge_of_constant_coeff_zero {m : ℕ} {κ S : Type} [CommRing S]
    {f : Pol_101 S fun _ : κ => m + 1} (hf : constantCoeff f = 0) (n : ℕ) :
    ∀ a ∈ (f ^ n).support, n ≤ a.degree := by
  classical
  induction n with
  | zero => intro a _; exact Nat.zero_le _
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mem_support_iff, ← constantCoeff_eq] at hc
      exact hc hf
    have h1 := ih b hb
    have h2 : 1 ≤ c.degree := Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff c).1 hc0)
    rw [map_add]; omega

private theorem polynomial_growth_le_mul_fifth_pow (c k : ℕ) :
    k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
  have galois_compatibility_of_surjective_hom : k ≤ c + k + 2 := by omega
  have hcs : c ≤ c + k + 2 := by omega
  have hs1 : 1 ≤ c + k + 2 := by omega
  have h1 : k * c ≤ (c + k + 2) ^ 4 :=
    calc k * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul galois_compatibility_of_surjective_hom hcs
      _ = (c + k + 2) ^ 2 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  have h2 : k * k * k ≤ (c + k + 2) ^ 4 :=
    calc k * k * k ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul galois_compatibility_of_surjective_hom galois_compatibility_of_surjective_hom) galois_compatibility_of_surjective_hom
      _ = (c + k + 2) ^ 3 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  calc k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k
      = 2 * (k * c) + (c + k + 2) ^ 4 * k + k * k * k * c := by ring
    _ ≤ 2 * (c + k + 2) ^ 4 + (c + k + 2) ^ 4 * k + (c + k + 2) ^ 4 * c := by
        have h3 := Nat.mul_le_mul_right c h2
        omega
    _ = 1 * (c + k + 2) ^ 5 := by ring
    _ ≤ (c + k + 1) * (c + k + 2) ^ 5 := Nat.mul_le_mul_right _ (by omega)

private theorem aeval_witt_constant_coeff {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (witt_vector_mv_polynomial_eval p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X]

private theorem constant_coeff_eval_of_variables_vanish {A ι κ R : Type} [CommRing A] [CommRing R]
    (h : A →+* MvPolynomial κ R) (v : ι → MvPolynomial κ R) (wed_100 : ∀ i, constantCoeff (v i) = 0)
    (P : MvPolynomial ι A) : constantCoeff (eval₂ h v P) = constantCoeff (h (constantCoeff P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [wed_100]

private theorem constant_coeff_algebra_map {m : ℕ} {κ K S : Type} [Field K] [CommRing S] [Algebra K S]
    (r : K) : constantCoeff (algebraMap K (Pol_101 S fun _ : κ => m + 1) r) = algebraMap K S r := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.constantCoeff_C]

private theorem one_add_mul_neg_geom_sum {R : Type} [CommRing R] (u : R) (n : ℕ) :
    (1 + u) * ∑ i ∈ Finset.range n, (-u) ^ i = 1 - (-u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

end polynomial_change_of_variables

open polynomial_change_of_variables in
theorem polynomial_change_of_variables_1 : polynomial_change_of_variables := by
  intro special_linear hSub p _ m Γ c k T E K S σ ν η _ _ _ _ _ _ _ _ ρ x g w hΓ hk hT hE hρ hx hu hg
  obtain ⟨hmono, bounded_field_representation_one, hmul, -⟩ := special_linear p K (m + 1) η S w
  obtain ⟨-, a', ha', h_arg_4623⟩ := hu
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set e : ℝ := ((p : ℝ) ^ m)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hpe : (p : ℝ) ^ m * e = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0.ne')
  have h_loc_9611 : ∀ (r : ℕ) (b : WittVector p S), bounded_adjoin_representation p K (m + 1) w r b →
      b.coeff 0 ∈ witt_evaluation_submodule p K (m + 1) w (r * e) := by
    intro r b hb
    refine hmono (le_of_eq ?_) (hb 0 (Nat.succ_pos m))
    rw [he, zero_add, pow_one, pow_succ]
    field_simp
  set z := lift_witt_polynomial_coordinates p m x g with hz
  set d : ℕ := (c + k + 2) ^ 4 with hd
  set ScaledDerivationConditions := (witt_vector_mv_polynomial_eval p K z (complement_jacobian ρ)).coeff 0 with h_diff
  set y : σ ⊕ ν → Pol_101 S fun _ : σ ⊕ ν => m + 1 := fun l =>
    (eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)).coeff 0 with hy
  have h_le_1280 : ∀ l, (z l).coeff 0 = C ((x l).coeff 0) + y l := by
    intro l
    simp only [hz, hy, lift_witt_polynomial_coordinates, WittVector.add_coeff_zero, WittVector.map_coeff]
  have huni : ∀ i : σ ⊕ ν, (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0 =
      X ⟨(i, 0), Nat.succ_pos m⟩ := by
    intro i
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
  have hy0 : ∀ l, y l ∈ witt_bounded_submodule m (σ ⊕ ν) K w (d * e) 0 := by
    intro l
    have h1 : y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
        (fun i => (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
      simp only [hy, coe_eval₂Hom]
      rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
      rfl
    rw [h1]
    refine witt_evaluation_product_bound hmono bounded_field_representation_one hmul _ _ _ (γ := d * e) (β := -(d * e)) (fun a => ?_)
      (fun i => ?_) (fun a _ => by simp)
    · rw [RingHom.comp_apply, WittVector.constantCoeff_apply, WittVector.map_coeff]
      refine constant_mem_witt_bounded (hmono (le_of_eq ?_) (h_loc_9611 _ _ ((hg l).2.1 a)))
      push_cast; ring
    · rw [huni]; exact mem_witt_bounded_submodule_neg bounded_field_representation_one _ _
  have hce : 0 ≤ (c : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0
  have h_loc_18099 : ∀ l, y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
      (fun i => (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
    intro l
    simp only [hy, coe_eval₂Hom]
    rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
    rfl
  have hyc : ∀ l, constantCoeff (y l) = 0 := by
    intro l
    have hg0 : constantCoeff (g l) = 0 := by
      have h1 := (hg l).1
      rwa [← constantCoeff_eq] at h1
    have h_loc_24386 : ∀ i : σ ⊕ ν,
        constantCoeff ((exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) = 0 := by
      intro i
      rw [huni]
      exact MvPolynomial.constantCoeff_X (R := S) _
    rw [h_loc_18099 l, constant_coeff_eval_of_variables_vanish _ _ h_loc_24386, hg0, map_zero, map_zero]
  set P0 : MvPolynomial (σ ⊕ ν) K :=
    (complement_jacobian ρ).map (WittVector.constantCoeff (p := p) (R := K)) with hP0
  have h_loc_16631 : ScaledDerivationConditions = aeval (fun l => (z l).coeff 0) P0 := (aeval_witt_constant_coeff z _).symm
  have hJx : (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)).coeff 0 = aeval (fun l => (x l).coeff 0) P0 :=
    (aeval_witt_constant_coeff x _).symm
  have ha0 : aeval (fun l => (x l).coeff 0) P0 * a'.coeff 0 = 1 := by
    have h1 := congrArg (fun b : WittVector p S => b.coeff 0) ha'
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, hJx] using h1
  have hZc : constantCoeff ScaledDerivationConditions = aeval (fun l => (x l).coeff 0) P0 := by
    rw [h_loc_16631, aeval_def, eval₂_comp_left, aeval_def]
    congr 1
    · exact RingHom.ext fun r => by rw [RingHom.comp_apply]; exact constant_coeff_algebra_map r
    · funext l
      simp only [Function.comp_apply, h_le_1280, map_add, MvPolynomial.constantCoeff_C, hyc, add_zero]
  set u : Pol_101 S fun _ : σ ⊕ ν => m + 1 := C (a'.coeff 0) * ScaledDerivationConditions - 1 with h_arg_6372
  have huc : constantCoeff u = 0 := by
    rw [h_arg_6372, map_sub, map_mul, MvPolynomial.constantCoeff_C, hZc, map_one]
    linear_combination ha0
  have wed_100 : ∀ l, (z l).coeff 0 ∈ witt_bounded_submodule m (σ ⊕ ν) K w (d * e) (c * e) := by
    intro l
    rw [h_le_1280]
    exact Submodule.add_mem _ (constant_mem_witt_bounded (h_loc_9611 c (x l) (hx l)))
      (witt_bounded_submodule_mono hmono hce (hy0 l))
  have h_le_7113 : ScaledDerivationConditions ∈ witt_bounded_submodule m (σ ⊕ ν) K w (d * e) (((k * k : ℕ) : ℝ) * (c * e)) := by
    rw [h_loc_16631, aeval_def]
    refine witt_evaluation_product_bound hmono bounded_field_representation_one hmul _ _ _ (γ := 0) (β := c * e) (fun a => ?_) wed_100
      (fun a ha => ?_)
    · rw [zero_mul, MvPolynomial.algebraMap_apply]
      refine constant_mem_witt_bounded ?_
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ bounded_field_representation_one
    · have h2 : a.degree ≤ (complement_jacobian ρ).totalDegree := le_totalDegree (support_map_subset _ _ ha)
      have h3 := total_degree_complement_jacobian_le ρ hρ
      have h4 : card ν ≤ k := by
        have h5 := hk
        rw [Fintype.card_sum] at h5
        omega
      have h5 : a.degree ≤ k * k := h2.trans (h3.trans (Nat.mul_le_mul_right _ h4))
      have abv_100 : (a.degree : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h5
      rw [zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right abv_100 hce
  have hα : 0 ≤ (c : ℝ) * e + ((k * k : ℕ) : ℝ) * (c * e) :=
    add_nonneg hce (mul_nonneg (Nat.cast_nonneg _) hce)
  have hus : u ∈ witt_bounded_submodule m (σ ⊕ ν) K w (d * e) (c * e + ((k * k : ℕ) : ℝ) * (c * e)) :=
    Submodule.sub_mem _ (bounded_witt_product hmul (constant_mem_witt_bounded (h_loc_9611 c a' h_arg_4623)) h_le_7113)
      (witt_bounded_submodule_mono hmono hα (one_mem_witt_bounded_submodule bounded_field_representation_one _))
  have hlo_161 := witt_bound_shift_of_constant_coeff_zero hmono hα hus huc
  set N := E * p ^ m with hN
  set W : Pol_101 S fun _ : σ ⊕ ν => m + 1 :=
    C (a'.coeff 0) * ∑ n ∈ Finset.range (T + 1), (-u) ^ n with hW
  have hWs : W ∈ witt_bounded_submodule m (σ ⊕ ν) K w (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e)))
      (c * e + 0) := by
    rw [hW]
    refine bounded_witt_product hmul (constant_mem_witt_bounded (h_loc_9611 c a' h_arg_4623))
      (Submodule.sum_mem _ fun n _ => ?_)
    have h1 := witt_bounded_submodule_mul bounded_field_representation_one hmul (Submodule.neg_mem _ hlo_161) n
    rwa [mul_zero] at h1
  refine ⟨W ^ N, fun I hI => ?_, ?_⟩
  · refine hmono ?_ (witt_bounded_submodule_mul bounded_field_representation_one hmul hWs N I)
    have exists_weighted_homogeneous_monic_relation : I.degree ≤ k * p ^ m := by
      have h1 := (twice_degree_le_index (p := p) hΓ I).trans (hI.trans hT)
      rw [mul_assoc] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
    have h_le_2070 : (I.degree : ℝ) * e ≤ k := by
      have h1 : (I.degree : ℝ) ≤ k * (p : ℝ) ^ m := by exact_mod_cast exists_weighted_homogeneous_monic_relation
      calc (I.degree : ℝ) * e ≤ k * (p : ℝ) ^ m * e := mul_le_mul_of_nonneg_right h1 he0
        _ = k := by rw [mul_assoc, hpe, mul_one]
    have key : (N : ℝ) * (c * e + 0) +
        (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e))) * (I.degree : ℝ) =
        E * c + (d + (k * k + 1) * c) * ((I.degree : ℝ) * e) := by
      rw [hN]; push_cast
      linear_combination ((E : ℝ) * c) * hpe
    have hA : (E : ℝ) * c ≤ k * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hE)
      (Nat.cast_nonneg c)
    have hB : ((d : ℝ) + (k * k + 1) * c) * ((I.degree : ℝ) * e) ≤ (d + (k * k + 1) * c) * k :=
      mul_le_mul_of_nonneg_left h_le_2070 (by positivity)
    have noe_100 : k * c + (d + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
      rw [hd]; exact polynomial_growth_le_mul_fifth_pow c k
    have hbd' : (k : ℝ) * c + ((d : ℝ) + (k * k + 1) * c) * k ≤
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast noe_100
    linarith [key, hA, hB, hbd']
  · have h_loc_20071 : C (a'.coeff 0) * ScaledDerivationConditions = 1 + u := by rw [h_arg_6372]; ring
    have height_bound_prod : W ^ N * ScaledDerivationConditions ^ N = (1 - (-u) ^ (T +  1)) ^ N := by
      rw [← mul_pow, hW, ← one_add_mul_neg_geom_sum, ←                      h_loc_20071]; ring
    rw [height_bound_prod]
    have hq : (-u) ^ (T + 1) ∈ truncation_ideal p m                 Γ T (σ ⊕ ν) S := by
      show ∀ a ∈ ((-u) ^ (T + 1)).support, T < index p m Γ a
      intro a ha
      have h1 := pow_support_degree_ge_of_constant_coeff_zero (by rw [map_neg, huc, neg_zero]) (T + 1) a ha
      have h2 := twice_degree_le_index (p := p) hΓ a
      omega
    obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (1 - (-u) ^ (T + 1)) 1 N
    rw [one_pow] at hr
    rw [hr, show (1 - (-u) ^ (T + 1) - 1 : Pol_101 S fun _ : σ ⊕ ν => m + 1) = -(-u) ^ (T + 1) by ring]
    exact Ideal.mul_mem_right _ _ (neg_mem hq)

end w_arith.FixedDegree_1
