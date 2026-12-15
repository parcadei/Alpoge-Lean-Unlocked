import P.UniformSectionFrameBounds_M98243
import P.EffectiveFormBoundMono_M66836
import P.CoeffMapZeroPreserving_M95482
import P.Jump_M41329

section

noncomputable section
namespace ExplicitBounds_1.MultivariateArithmetic.exponential_integrability_inequality
open w_arith w_arith.V _root_.AbcStatement_1 MvPolynomial w_arith.V.EffectiveForm_1 MultivariateArithmetic.GrowthDualityHypotheses
open Fintype (card)

namespace intermediate_number_field_generator_bound

def split_polynomial_variables {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map_sum_equiv {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (split_polynomial_variables Q) := by
  unfold subst split_polynomial_variables
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_subst_eq_aeval {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((split_polynomial_variables Q).coeff m) := by
  rw [subst_eq_map_sum_equiv, coeff_map]
  rfl

theorem coeff_coeff_sum_alg_equiv {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem degree_sum_elim {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem total_degree_coeff_sum_alg_equiv_le {R S₁ S₂ : Type} [CommSemiring R]
    (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, coeff_coeff_sum_alg_equiv] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [degree_sum_elim] at hle
  change γ.degree ≤ _
  omega

theorem coeff_split_eq_zero {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (split_polynomial_variables Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [split_polynomial_variables, GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coeff_coeff_sum_alg_equiv] using key

theorem bounded_split_coeff {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded_1 g Q)
    (m : ι →₀ ℕ) : Bounded_1 g ((split_polynomial_variables Q).coeff m) :=
  GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_equiv_coeff_2 (GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le hQ _) m

def restricted_jacobian {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sum_eq_sum_compl_of_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem aeval_restricted_jacobian_det_ne_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : polynomial_coordinate_family_condition T q x) :
        aeval x (restricted_jacobian T q).det ≠ 0 := by
  intro dif_105
  set M := (restricted_jacobian T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← dif_105, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_sum_compl_of_zero T _ fun l hl => by simp [w, hl]]
    have h_loc_18471 := congrFun wed_100 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, restricted_jacobian, Matrix.of_apply,
      Pi.zero_apply] at h_loc_18471
    rw [← h_loc_18471]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine height_cons_one_le_sum (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem exists_derivations_diagonal_on_complement {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} →
      Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F), ∀ k j : {i // i ∉ T}, D k (q j) = if k =
          j then (restricted_jacobian T q).det else 0 := by
  refine ⟨fun k => ∑ l, (restricted_jacobian T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (restricted_jacobian T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (restricted_jacobian T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [restricted_jacobian, mul_comm] using h
  · simpa [restricted_jacobian, mul_comm, hkj, Ne.symm hkj] using h

theorem aeval_sum_alg_equiv {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) =
        aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def place_degree_bound {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem degree_index_injective {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (place_degree_bound : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [place_degree_bound] using DFunLike.congr_fun h j)

def polynomial_of_coeff_table {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (place_degree_bound β) (a β)

theorem coeff_polynomial_of_table {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (polynomial_of_coeff_table a).coeff (place_degree_bound β) = a β := by
  classical
  rw [polynomial_of_coeff_table, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (degree_index_injective h) hβ'
  · simp

theorem coeff_table_eq_zero_or_entry {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (polynomial_of_coeff_table a).coeff α = 0 ∨ ∃ β, (polynomial_of_coeff_table a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), place_degree_bound β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, coeff_polynomial_of_table a β⟩
  · refine .inl ?_
    rw [polynomial_of_coeff_table, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem total_degree_coeff_table_le {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (polynomial_of_coeff_table a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (place_degree_bound β) j = ∑ j, (β j : ℕ) := by simp [place_degree_bound]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem aeval_coeff_table {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (polynomial_of_coeff_table a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [polynomial_of_coeff_table, aeval_monomial, Finsupp.prod_fintype, place_degree_bound, Algebra.smul_def]

theorem polynomial_of_coeff_table_ne_zero {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : polynomial_of_coeff_table a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := coeff_polynomial_of_table a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def tangent_minor_polynomial {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def elimination_coefficient {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, tangent_minor_polynomial T ρ l j ^ (β j : ℕ)

theorem bounded_substitution_monomial {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, Bounded_1 g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded_1 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (elimination_coefficient T ρ l β) := by
  have hgen : ∀ j, Bounded_1 g (tangent_minor_polynomial T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hg (GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
  have := GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod Finset.univ
      (fun j => tangent_minor_polynomial T ρ l j ^ (β j : ℕ)) fun j _ =>
    GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 (hgen j) (β j : ℕ))
  simpa [elimination_coefficient] using this

theorem subst_monomial_eq_prod {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (elimination_coefficient T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, elimination_coefficient, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [tangent_minor_polynomial]

theorem exists_nonzero_relation_of_card_lt {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (place_degree_bound m)
  have exists_det_difference_representation : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot exists_det_difference_representation
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have h_loc_1208 : m = place_degree_bound fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [place_degree_bound]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [h_loc_1208]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem height_zero {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem coeff_table_evaluation_bound {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ)
    (hx : polynomial_coordinate_family_condition T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (elimination_coefficient T ρ l β) = 0) :
    tuple_height_bound_1 (card ({i // i ∉ T} ⊕ Option T) * D) r
        fun o : Option T => o.elim (x l) fun t =>
        x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := polynomial_of_coeff_table a with h_loc_14994
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [h_loc_14994, aeval_coeff_table, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_monomial_eq_prod]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have eva_108 : W' ≠ 0 := fun h => polynomial_of_coeff_table_ne_zero ha
      ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, stable_subspace_of_commuting_span⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 eva_108)
  obtain ⟨DualDerivationBasis, h_loc_9630⟩ := exists_derivations_diagonal_on_complement T q
  have key := MultivariateArithmetic.GrowthDualityHypotheses.Pol_100.polynomial_elimination_condition_holds_3 (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (restricted_jacobian T q).det DualDerivationBasis (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (aeval_restricted_jacobian_det_ne_zero T q x hx) h_loc_9630
    (by rw [hW', aeval_sum_alg_equiv]; exact hW)
        (fun β' hβ' => stable_subspace_of_commuting_span β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (total_degree_coeff_sum_alg_equiv_le W β).trans (total_degree_coeff_table_le a)
  · rw [hW', coeff_coeff_sum_alg_equiv]
    rcases coeff_table_eq_zero_or_entry a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, height_zero]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact key

end intermediate_number_field_generator_bound
open intermediate_number_field_generator_bound in
theorem number_field_generator_estimate : intermediate_number_field_generator_bound := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have blo_104 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set relation_idempotent_presentation := card ({i // i ∉ T} ⊕ Option T) with h_loc_7048
  set D := (relation_idempotent_presentation * g + 1) ^ card ι with hD
  set n := relation_idempotent_presentation * (D * g) with hn
  have noe_100 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded_1 n (elimination_coefficient T ρ l β) :=
    fun β => bounded_substitution_monomial T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (split_polynomial_variables (elimination_coefficient T ρ l β)).coeff m with hA
  have h_loc_10305 : ∀ m β, aeval p (A m β) = (subst p (elimination_coefficient T ρ l β)).coeff m :=
    fun m β => (coeff_subst_eq_aeval _ _ _).symm
  have h_loc_18314 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (relation_idempotent_presentation * g + 1) * (D + 1) := by
      calc n + 1 ≤ relation_idempotent_presentation * (D * g) + (relation_idempotent_presentation * g + D + 1) := by omega
        _ = (relation_idempotent_presentation * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((relation_idempotent_presentation * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ relation_idempotent_presentation := by rw [blo_104, pow_succ']
  obtain ⟨a₀, ha₀, h_loc_11045⟩ := exists_nonzero_relation_of_card_lt (fun β => subst p (elimination_coefficient T ρ l β)) n
    (fun β m i hi => by rw [coeff_subst_eq_aeval, coeff_split_eq_zero _ m i ((noe_100 β).1.trans_lt hi),
                          map_zero])
    h_loc_18314
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) h_loc_11045
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_loc_10305, mul_comm]
  set g₁ := (D + 1) ^ relation_idempotent_presentation + n with hg₁
  obtain ⟨a, ha, h_loc_19600, h_loc_8005⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (bounded_split_coeff (noe_100 β) m)) hex
  have hsum : ∑ β, a β • subst p (elimination_coefficient T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← h_loc_8005 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_loc_10305, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg_of_number_field (p k))
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_arg_9240, h_arg_2766⟩ :=
    coeff_table_evaluation_bound p T ρ x l a _ hx ha h_loc_19600 (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have h_le_7122 : relation_idempotent_presentation ≤ G^[1] g := by
    rw [blo_104]
    exact hG.lev_100 (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.pow_le_span_bounded_monomials (hG.lev_100 (hG.mat_101 h_le_7122 (hG.le_iterate_of_growth 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.lev_100 h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.lev_100 (hG.pow_le_span_bounded_monomials h5 (hG.up h_le_7122 (by norm_num)))
      (hG.mat_101 (hG.up h_le_7122 (by norm_num)) (hG.mat_101 h4 (hG.le_iterate_of_growth 4 g)))
  have h_loc_9611 : G g₁ ≤ G' g := hL.le (hG.apply_le_iterate_succ h7) (by norm_num)
  have exists_weighted_homogeneous_monic_relation : relation_idempotent_presentation * D ≤ G' g := hL.le (hG.mat_101 (hG.up h_le_7122 (by norm_num)) h4) (by norm_num)
  exact ⟨H, h_ne_zero_173, h_loc_10253.trans exists_weighted_homogeneous_monic_relation,
    fun α => (h_arg_9240 α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_9611) hr0), h_arg_2766⟩

end ExplicitBounds_1.MultivariateArithmetic.exponential_integrability_inequality
