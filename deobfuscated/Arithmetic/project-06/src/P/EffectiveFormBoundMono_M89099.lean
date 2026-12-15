module
public import P.HomogeneousRelationOrGradientHeightBou_M28860

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.MvPolynomialSpecialization_2
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.ValuationIntegralityCriterion System

theorem sum_nat_abs_coeff_add_le {ι : Type} (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  have hQ : ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs =
      ∑ a ∈ Q.support, (Q.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by rw [Finset.sum_add_distrib, hP, hQ]

theorem coeff_mass_sum_le {ι κ : Type} (s : Finset κ)
    (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ k ∈ s, P k).support, ((∑ k ∈ s, P k).coeff a).natAbs ≤
      ∑ k ∈ s, ∑ a ∈ (P k).support, ((P k).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (sum_nat_abs_coeff_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem sum_nat_abs_coeff_monomial {ι : Type} (s : ι →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem bounded_prod_var_pow {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (c : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (hc : c.natAbs ≤ 2 ^ g) : Bounded_1 g (monomial s c) :=
  ⟨(totalDegree_monomial_le s c).trans hs, by rwa [sum_nat_abs_coeff_monomial]⟩

theorem bounded_add_monomials {ι : Type} {g : ℕ} (s t : ι →₀ ℕ) (c d : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (ht : (t.sum fun _ e => e) ≤ g)
    (hcd : c.natAbs + d.natAbs ≤ 2 ^ g) : Bounded_1 g (monomial s c + monomial t d) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_monomial_le s c).trans hs
  · exact (totalDegree_monomial_le t d).trans ht
  · refine (sum_nat_abs_coeff_add_le _ _).trans ?_
    rwa [sum_nat_abs_coeff_monomial, sum_nat_abs_coeff_monomial]

theorem coeff_norm_sum_rename {ι τ : Type} {f : ι → τ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem bounded_rename_of_le {ι τ : Type} {g : ℕ} {f : ι → τ} (hf : Function.Injective f)
    {P : MvPolynomial ι ℤ} (hP : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (coeff_norm_sum_rename hf P).le.trans hP.2⟩

theorem effective_form_bound_mono {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem bounded_variable_add_mul_variable {ι : Type} {g : ℕ} (hg : 2 ≤ g) (a b : ι) {c : ℕ}
    (hc : c ≤ 2) : Bounded_1 g (X a + C (c : ℤ) * X b) := by
  have h : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [C_mul_X_eq_monomial]
  exact bounded_add_monomials _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)

theorem bounded_var_sub_one {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    Bounded_1 g (X a - 1 : MvPolynomial ι ℤ) := by
  have h : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [sub_eq_add_neg, ← C_1, ← C_neg, C_apply]
  exact bounded_add_monomials _ _ _ _ (by simp; omega) (by simp) (by simp; omega)

theorem degree_coeff_bound_variable {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    Bounded_1 g (X a : MvPolynomial ι ℤ) :=
  bounded_prod_var_pow _ _ (by simp; omega) (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)

theorem bounded_int_const {ι : Type} {g : ℕ} {c : ℕ} (hc : c ≤ 2 ^ g) :
    Bounded_1 g (C (c : ℤ) : MvPolynomial ι ℤ) := by
  rw [C_apply]
  exact bounded_prod_var_pow _ _ (by simp) (by simpa using hc)

theorem sum_mul_aeval_pderiv_X_eq_coord {V F : Type} [Fintype V] [Field F]
    (w y : V → F) (a : V) : ∑ l, w l * aeval y (pderiv l (X a : MvPolynomial V ℤ)) = w a := by
  classical
  rw [Finset.sum_eq_single a (fun l _ hl => by rw [pderiv_X_of_ne hl.symm, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ a) h, pderiv_X_self, map_one, mul_one]

theorem aeval_smul_of_is_homogeneous {ι : Type} {φ : MvPolynomial ι ℤ} {D : ℕ}
    (hφ : φ.IsHomogeneous D) (t : ℚ) (z : ι → ℚ) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

def transform_at_variable {σ : Type} (s₀ : σ) (p : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ α ∈ p.support, monomial (α + Finsupp.single s₀ (p.totalDegree - Finsupp.degree α)) (p.coeff α)

theorem is_homogeneous_transform_at_variable {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) : (transform_at_variable s₀ p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_
  have h : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  rw [map_add, Finsupp.degree_single]
  omega

theorem aeval_transform_of_eq_one {σ A : Type} [CommRing A] (s₀ : σ)
    (p : MvPolynomial σ ℤ) (f : σ → A) (hf : f s₀ = 1) :
    aeval f (transform_at_variable s₀ p) = aeval f p := by
  conv_rhs => rw [p.as_sum]
  simp only [transform_at_variable, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), hf, one_pow, mul_one]

theorem coeff_transform_nat_abs_le {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) :
    ∑ a ∈ (transform_at_variable s₀ p).support, ((transform_at_variable s₀ p).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs :=
  (coeff_mass_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => (sum_nat_abs_coeff_monomial _ _).le)

theorem transform_rename_ne_zero {σ : Type} (s₀ : σ) {P : σ → Prop}
    (hP : ∀ s, P s → s ≠ s₀) {H : MvPolynomial (Subtype P) ℤ} (hH : H ≠ 0) :
    transform_at_variable s₀ (rename Subtype.val H) ≠ 0 := by
  classical
  intro h0
  have key := aeval_transform_of_eq_one s₀ (rename Subtype.val H)
    (fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) (by simp)
  have com_102 : ((fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) ∘ Subtype.val :
      Subtype P → _) = X ∘ Subtype.val := funext fun t => by simp [hP t.1 t.2]
  rw [h0, map_zero, aeval_rename, com_102] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

abbrev leading_variable_type (S : System) (lead : S.B → S.σ) : Type :=
  {s : S.σ // ¬lead (S.β (.inl s)) ≠ s}

def independent_triple_equiv (S : System) (lead : S.B → S.σ) :
    S.σ ⊕ S.ν ≃ S.IndependentTriple lead ⊕ (leading_variable_type S lead ⊕ S.ν) :=
  (Equiv.sumCongr (Equiv.sumCompl fun s => lead (S.β (.inl s)) ≠ s).symm (Equiv.refl S.ν)).trans
    (Equiv.sumAssoc _ _ _)

theorem symm_inl_independent_triple (S : System) (lead : S.B → S.σ) (t : S.IndependentTriple lead) :
    (independent_triple_equiv S lead).symm (.inl t) = .inl t.1 := by
  simp [independent_triple_equiv]

theorem index_equiv_symm_inr_inl (S : System) (lead : S.B → S.σ) (s : leading_variable_type S lead) :
    (independent_triple_equiv S lead).symm (.inr (.inl s)) = .inl s.1 := by
  simp [independent_triple_equiv]

theorem lead_index_inr (S : System) (lead : S.B → S.σ) (j : S.ν) :
    independent_triple_equiv S lead (.inr j) = .inr (.inr j) := by
  simp [independent_triple_equiv]

def auxiliary_variable_map (S : System) (lead : S.B → S.σ) :
    leading_variable_type S lead ⊕ S.ν → MvPolynomial (S.IndependentTriple lead ⊕ (leading_variable_type S lead ⊕ S.ν)) ℤ :=
  Sum.elim (fun s => X (.inr (.inl s)) - 1) fun i => rename (independent_triple_equiv S lead) (S.ρ i)

theorem variable_reindex_compatibility (S : System) (lead : S.B → S.σ) {F : Type} [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.CubicSplittingHeightData x v) (hN : S.leading_coordinate_condition_1 lead x) :
    Tangent_1 (auxiliary_variable_map S lead) (x ∘ (independent_triple_equiv S lead).symm)
      fun s => v s.1 ∘ (independent_triple_equiv S lead).symm := by
  classical
  obtain ⟨h0, dif_105, wed_100, hsum⟩ := h
  set e := independent_triple_equiv S lead with he
  have heval : ∀ P : MvPolynomial (S.σ ⊕ S.ν) ℤ, aeval (x ∘ e.symm) (rename e P) = aeval x P :=
    fun P => by rw [aeval_rename]; simp [Function.comp_def]
  have h_loc_8868 : ∀ (l : S.σ ⊕ S.ν) (P : MvPolynomial (S.σ ⊕ S.ν) ℤ),
      aeval (x ∘ e.symm) (pderiv (e l) (rename e P)) = aeval x (pderiv l P) :=
    fun l P => by rw [pderiv_rename e.injective, heval]
  have hlead : ∀ s : leading_variable_type S lead, x (.inl s.1) = 1 := fun s => by
    have h1 := hN.2 s.1
    rwa [not_not.mp s.2] at h1
  refine ⟨?_, ?_, fun s t => ?_, ?_⟩
  · rintro (s | i)
    · simp [auxiliary_variable_map, he, index_equiv_symm_inr_inl, hlead]
    · simp only [auxiliary_variable_map, Sum.elim_inr, ← he, heval, h0]
  · set M := Matrix.of fun i j : leading_variable_type S lead ⊕ S.ν =>
      aeval (x ∘ e.symm) (pderiv (.inr j) (auxiliary_variable_map S lead i))
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s j
      simp [M, Matrix.toBlocks₁₂, auxiliary_variable_map, pderiv_X]
    have h_loc_5274 : M.toBlocks₁₁ = 1 := by
      ext s s'
      by_cases hs : s = s'
      · subst hs
        simp [M, Matrix.toBlocks₁₁, auxiliary_variable_map]
      · simp [M, Matrix.toBlocks₁₁, auxiliary_variable_map, hs]
    have h_loc_5346 : M.toBlocks₂₂ = Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, auxiliary_variable_map, Sum.elim_inr]
      rw [← lead_index_inr S lead j, h_loc_8868]
    change M.det ≠ 0
    rw [← Matrix.fromBlocks_toBlocks M, h12, h_loc_5274, h_loc_5346, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact dif_105
  · change v s.1 (e.symm (.inl t)) = _
    rw [he, symm_inl_independent_triple, wed_100]
    by_cases hst : s = t
    · simp [hst]
    · have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hst']
  · rintro s (s' | i)
    · simp only [auxiliary_variable_map, Sum.elim_inl, map_sub, pderiv_one, sub_zero, Function.comp_apply]
      rw [sum_mul_aeval_pderiv_X_eq_coord (fun l => v s.1 (e.symm l)), he, index_equiv_symm_inr_inl, wed_100]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hss
      have h2 := s.2
      rw [hss] at h2
      exact h2 (not_not.mp s'.2)
    · simp only [auxiliary_variable_map, Sum.elim_inr]
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ← he, h_loc_8868]
      exact hsum s.1 i

open Classical in
def coordinate_relation_polynomial_1 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then 1 else X (e m.2.1)

open Classical in
def pair_indexed_relation_polynomial {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then C ((m.2.2 : ℕ) : ℤ) else X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1)

def pair_coordinate_value {ι F : Type} [Field F] (x : ι → F) (m : ι × ι × Fin 3) : F :=
  x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F)

def coordinate_pair_value {σ ι F : Type} [Field F] (x : ι → F) (v : σ → ι → F) (s : σ)
    (m : ι × ι × Fin 3) : F :=
  (v s m.1 * x m.2.1 - x m.1 * v s m.2.1) / x m.2.1 ^ 2

theorem bounded_coordinate_relations {ι V F : Type} [Field F] {g : ℕ} (hg : 2 ≤ g) (e : ι ≃ V)
    (x : ι → F) (m : ι × ι × Fin 3) : Bounded_1 g (pair_indexed_relation_polynomial e x m) ∧ Bounded_1 g (coordinate_relation_polynomial_1 e x m) := by
  have hc : (m.2.2 : ℕ) ≤ 2 := Nat.le_of_lt_succ m.2.2.isLt
  have h2 : 2 ≤ 2 ^ g := hg.trans Nat.lt_two_pow_self.le
  unfold pair_indexed_relation_polynomial coordinate_relation_polynomial_1
  split_ifs
  · refine ⟨bounded_int_const (hc.trans h2), ?_⟩
    simpa using bounded_int_const (ι := V) (c := 1) (h2.trans' (by norm_num))
  · exact ⟨bounded_variable_add_mul_variable hg _ _ hc, degree_coeff_bound_variable (by omega) _⟩

theorem coordinate_relation_eval_spec {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F)
    (m : ι × ι × Fin 3) : aeval (x ∘ e.symm) (coordinate_relation_polynomial_1 e x m) ≠ 0 ∧
      aeval (x ∘ e.symm) (coordinate_relation_polynomial_1 e x m) * pair_coordinate_value x m =
        aeval (x ∘ e.symm) (pair_indexed_relation_polynomial e x m) := by
  unfold coordinate_relation_polynomial_1 pair_indexed_relation_polynomial pair_coordinate_value
  split_ifs with h
  · simp [h]
  · refine ⟨by simpa using h, ?_⟩
    simp
    field_simp

theorem coordinate_relation_deriv_identity {σ ι V F : Type} [Fintype V] [Field F] (e : ι ≃ V) (x : ι → F)
    (v : σ → ι → F) (s : σ) (m : ι × ι × Fin 3) :
    aeval (x ∘ e.symm) (coordinate_relation_polynomial_1 e x m) * coordinate_pair_value x v s m =
      ∑ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm) (pderiv l (pair_indexed_relation_polynomial e x m)) -
        aeval (x ∘ e.symm) (pderiv l (coordinate_relation_polynomial_1 e x m)) * pair_coordinate_value x m) := by
  unfold coordinate_relation_polynomial_1 pair_indexed_relation_polynomial pair_coordinate_value coordinate_pair_value
  split_ifs with h
  · simp [h]
  · have key : ∀ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm)
          (pderiv l (X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1))) -
          aeval (x ∘ e.symm) (pderiv l (X (e m.2.1))) * (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) =
        (v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.1))) +
          (((m.2.2 : ℕ) : F) - (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) *
            ((v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.2.1)))) := fun l => by
      rw [map_add, pderiv_C_mul, map_add, map_mul, aeval_C]
      simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast]
      ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mul_aeval_pderiv_X_eq_coord, sum_mul_aeval_pderiv_X_eq_coord]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_X]
    field_simp
    ring

end w_arith.V.CoprimeSumHypotheses.MvPolynomialSpecialization_2
