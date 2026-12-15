import Mathlib
import P.SmallRangeSequence_M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def GradedFractionGenerators (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem mem_graded_fraction_generators_mono {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ GradedFractionGenerators A g N) :
    p ∈ GradedFractionGenerators A g N' := by
  rw [GradedFractionGenerators, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem mul_mem_graded_fraction_generators {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ GradedFractionGenerators A g N) (hq : q ∈ GradedFractionGenerators A g N') :
    p * q ∈ GradedFractionGenerators A g (N + N') := by
  classical
  rw [GradedFractionGenerators, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem constant_mem_graded_generators (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ GradedFractionGenerators A g 0 := by
  classical
  rw [GradedFractionGenerators, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem variable_mem_graded_generators_1 {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ GradedFractionGenerators A g (g x) := by
  classical
  rw [GradedFractionGenerators, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem pow_mem_graded_fraction_generators {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ GradedFractionGenerators A g N) (n : ℕ) :
    p ^ n ∈ GradedFractionGenerators A g (n * N) := by
  induction n with
  | zero => simpa using constant_mem_graded_generators (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_graded_fraction_generators ih hp

theorem graded_fraction_generators_prod {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ GradedFractionGenerators A g (a i)) : (∏ i ∈ t, f i) ∈ GradedFractionGenerators A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using constant_mem_graded_generators (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_graded_fraction_generators (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem graded_image_of_monomial_bound {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ GradedFractionGenerators B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ GradedFractionGenerators A g N) :
    φ p ∈ GradedFractionGenerators B g' N' := by
  rw [GradedFractionGenerators, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem pderiv_mem_graded_generators {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ GradedFractionGenerators A g N) :
    pderiv x p ∈ GradedFractionGenerators A g N := by
  classical
  refine graded_image_of_monomial_bound (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, GradedFractionGenerators, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem aeval_mem_graded_generators {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ GradedFractionGenerators A g 0) :
    Polynomial.aeval q P ∈ GradedFractionGenerators A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact mem_graded_fraction_generators_mono (Nat.zero_le _) (by simpa using pow_mem_graded_fraction_generators hq i)

theorem mem_graded_generators_iff {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ GradedFractionGenerators A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [GradedFractionGenerators, mem_restrictSupport_iff]
  rfl

end Graded

def paired_block_indices (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ lift_paired_indices J}

def paired_index_weight : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem cast_add_mem_lifted_indices {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ lift_paired_indices J :=
  ⟨i, hi, Or.inl rfl⟩

theorem nat_add_mem_lifted_indices {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ lift_paired_indices J :=
  ⟨i, hi, Or.inr rfl⟩

theorem variable_mem_graded_generators {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : coordinate_variable i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight 1 :=
  variable_mem_graded_generators_1 (g := paired_index_weight) (fun k hk => by cases hk; exact cast_add_mem_lifted_indices hi)

theorem directional_valuation_mem {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : directional_valuation i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight 1 :=
  variable_mem_graded_generators_1 (g := paired_index_weight) (fun k hk => by cases hk; exact nat_add_mem_lifted_indices hi)

theorem torsion_coordinate_mem_graded_generators {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : torsion_x_mem_valuation_subring i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N :=
  mem_graded_fraction_generators_mono (Nat.zero_le _) (variable_mem_graded_generators_1 (g := paired_index_weight) (fun k hk => by cases hk))

theorem local_weight_mem_graded_generators {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : coordinate_local_weight i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N :=
  mem_graded_fraction_generators_mono (Nat.zero_le _) (variable_mem_graded_generators_1 (g := paired_index_weight) (fun k hk => by cases hk))

theorem four_point_parameter_mem (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    four_point_parameter l i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight 3 := by
  have h1 : directional_valuation i - coordinate_local_weight i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight 1 := Submodule.sub_mem _ (directional_valuation_mem hi) (local_weight_mem_graded_generators i)
  have h2 : coordinate_variable i - torsion_x_mem_valuation_subring i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight 1 := Submodule.sub_mem _ (variable_mem_graded_generators hi) (torsion_coordinate_mem_graded_generators i)
  have h3 : MvPolynomial.C (exists_adjoin_generator_smul_sq l) + coordinate_variable i + torsion_x_mem_valuation_subring i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (mem_graded_fraction_generators_mono (Nat.zero_le _) (constant_mem_graded_generators _)) (variable_mem_graded_generators hi))
      (torsion_coordinate_mem_graded_generators i)
  have := mul_mem_graded_fraction_generators h3 (pow_mem_graded_fraction_generators h2 2)
  exact Submodule.sub_mem _ (mem_graded_fraction_generators_mono (by norm_num) (pow_mem_graded_fraction_generators h1 2)) this

theorem bounded_eval_mem_graded_generators (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : FiniteScaleParameters l J D F ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (coordinate_variable i - torsion_x_mem_valuation_subring i) ^ (2 * D - 2 * m i) * four_point_parameter l i ^ m i else torsion_x_mem_valuation_subring i ^ m i) ∈
        GradedFractionGenerators (paired_block_indices J) paired_index_weight (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : coordinate_variable i - torsion_x_mem_valuation_subring i ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight 1 := Submodule.sub_mem _ (variable_mem_graded_generators hi) (torsion_coordinate_mem_graded_generators i)
      refine mem_graded_fraction_generators_mono ?_ (mul_mem_graded_fraction_generators (pow_mem_graded_fraction_generators h2 _) (pow_mem_graded_fraction_generators (four_point_parameter_mem l hi) _))
      omega
    · exact mem_graded_fraction_generators_mono (Nat.zero_le _) (by simpa using pow_mem_graded_fraction_generators (torsion_coordinate_mem_graded_generators (J := J) (N := 0) i) (m i))
  have := graded_fraction_generators_prod Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using mul_mem_graded_fraction_generators (constant_mem_graded_generators (A := paired_block_indices J) (g := paired_index_weight) (F.coeff m)) this

theorem partial_mem_graded_generators {l : ℂ} (Λ : PeriodPairCorrespondence l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : polynomial_index_type_2}
    (hq : q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N) : four_coordinate_derivation Λ i q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N := by
  simp only [four_coordinate_derivation, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := mul_mem_graded_fraction_generators (local_weight_mem_graded_generators (J := J) (N := 0) i) (pderiv_mem_graded_generators (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := mul_mem_graded_fraction_generators (aeval_mem_graded_generators (N := 0) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) (torsion_coordinate_mem_graded_generators (J := J) (N := 0) i))
      (pderiv_mem_graded_generators (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem directional_mem_graded_generators {l : ℂ} (Λ : PeriodPairCorrespondence l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : polynomial_index_type_2}
    (hq : q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N) : directional_derivation Λ v q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • four_coordinate_derivation Λ i) q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (partial_mem_graded_generators Λ j hq)) ih
  exact key Finset.univ

theorem iterate_mem_graded_generators {l : ℂ} (Λ : PeriodPairCorrespondence l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : polynomial_index_type_2}
    (hq : q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N) : shift_polynomial_index Λ κ q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : polynomial_index_type_2), r ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N →
      (⇑(directional_derivation Λ v))^[k] r ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact directional_mem_graded_generators Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem spec_inl (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem spec_inr_1 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem spec_mem_graded_generators {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : polynomial_index_type_2}
    (hq : q ∈ GradedFractionGenerators (paired_block_indices J) paired_index_weight N) : spec a q ∈ GradedFractionGenerators (lift_paired_indices J) (fun _ => 1) N := by
  classical
  refine graded_image_of_monomial_bound (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ GradedFractionGenerators (lift_paired_indices J) (fun _ => 1) (s x * paired_index_weight x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [spec_inl]
      by_cases hk : k ∈ lift_paired_indices J
      · have := pow_mem_graded_fraction_generators (variable_mem_graded_generators_1 (A := lift_paired_indices J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [paired_index_weight, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using constant_mem_graded_generators (A := lift_paired_indices J) (g := fun _ => 1) (1 : ℂ)
    · rw [spec_inr_1]
      have := pow_mem_graded_fraction_generators (constant_mem_graded_generators (A := lift_paired_indices J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [paired_index_weight, Sum.elim_inr, mul_zero] using this
  have := graded_fraction_generators_prod s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * paired_index_weight x = Finsupp.weight paired_index_weight s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := mul_mem_graded_fraction_generators (constant_mem_graded_generators (A := lift_paired_indices J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact mem_graded_fraction_generators_mono hw h2

theorem support_and_degree_of_graded {J : Finset (Fin 4)} {N : ℕ} {b : GeneratedDegreeBound} (hb : b ∈ GradedFractionGenerators (lift_paired_indices J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (lift_paired_indices J) ∧ b.totalDegree ≤ N := by
  rw [mem_graded_generators_iff] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, entry_bound_and_exists_pullback⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp entry_bound_and_exists_pullback) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

theorem graded_polynomial_property_1 : Z.graded_polynomial_condition := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact support_and_degree_of_graded (spec_mem_graded_generators _ (iterate_mem_graded_generators Λ κ (bounded_eval_mem_graded_generators l J D F hF)))

end residue_matrix_condition_6.WeierstrassPolynomials_1

