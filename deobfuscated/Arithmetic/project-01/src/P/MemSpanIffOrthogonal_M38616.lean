import P.ThetaValueTable_M75688
import P.EffectiveForm_M76620

namespace NumberFieldEmbeddings_1

open Matrix Submodule ind_102.val_166 ind_102.FieldCoordinates

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem mem_span_iff_orthogonal {w : ι → F} : w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h => by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

theorem annihilator_inclusion_iff_exists_matrix [DecidableEq ι] {W : Submodule F (ι → F)} : (∀ v, (∀ r ∈ R, v ⬝ᵥ r = 0) → v ∈ W) ↔
    ∃ P : Matrix ι ι F, ∀ i, P i ∈ span F R ∧ (fun j => (if j = i then 1 else 0) - P j i) ∈ W := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ v k => ?_⟩
  · let U : Submodule F (ι → F) := ⨅ r ∈ R, LinearMap.ker (dotProductBilin F F r)
    have mem (v) : v ∈ U ↔ ∀ r ∈ R, v ⬝ᵥ r = 0 := by simp [U, dotProduct_comm v]
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    refine ⟨1 - LinearMap.toMatrix' (U.subtype ∘ₗ π), fun i => ⟨mem_span_iff_orthogonal.2 fun d k => ?_, ?_⟩⟩
    · have := congrArg (·.1 i) (LinearMap.congr_fun hπ ⟨d, (mem d).2 k⟩)
      rw [dotProduct_comm]
      change ((1 - LinearMap.toMatrix' (U.subtype ∘ₗ π)) *ᵥ d) i = 0
      rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      exact sub_eq_zero.2 this.symm
    · convert h _ ((mem _).1 (π (Pi.single i 1)).2) using 2 with j
      simp [Matrix.one_apply]
  · convert W.sum_mem fun i (_ : i ∈ Finset.univ) => W.smul_mem (v i) (h i).2 using 1
    funext j
    have := mem_span_iff_orthogonal.1 (h j).1 v k
    simp only [dotProduct] at this
    simp [mul_sub, this]

end

open Eff_100

theorem list_coordinates_of_fn {t : ℕ} (v : Fin t → Alg_100) : smul_one_add_smul_apply t (List.ofFn v) = v := funext fun i => by simp [smul_one_add_smul_apply]

theorem list_range_coordinates {t : ℕ} (f : ℕ → Alg_100) : smul_one_add_smul_apply t ((List.range t).map f) = fun i : Fin t => f i :=
  funext fun i => by simp [smul_one_add_smul_apply]

theorem dot_product_eq_sum_get (t : ℕ) (a b : List Alg_100) :
    smul_one_add_smul_apply t a ⬝ᵥ smul_one_add_smul_apply t b = ((List.range t).map fun i => a.getD i 0 * b.getD i 0).sum :=
  Fin.sum_univ_eq_sum_range (fun i => a.getD i 0 * b.getD i 0) t

theorem forall_vectors_iff_forall_lists {t : ℕ} {p : (Fin t → Alg_100) → Prop} : (∀ v, p v) ↔ ∀ v, p (smul_one_add_smul_apply t v) :=
  ⟨fun h _ => h _, fun h v => list_coordinates_of_fn v ▸ h _⟩

theorem span_membership_list_certificate {t : ℕ} {w : List Alg_100} {R : List (List Alg_100)} :
    smul_one_add_smul_apply t w ∈ span Alg_100 (smul_one_add_smul_apply t '' {r | r ∈ R}) ↔ ∃ c : List (Alg_100 × List Alg_100), (∀ x ∈ c, x.2 ∈ R) ∧
      ∀ i ∈ List.range t, w.getD i 0 = (c.map fun x => x.1 * x.2.getD i 0).sum := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => ?_⟩
  · obtain ⟨n, a, r, e⟩ := mem_span_set'.1 h
    choose s hs eval_sum_smul_basis using fun j => (r j).2
    refine ⟨List.ofFn fun j => (a j, s j), List.forall_mem_ofFn_iff.2 hs, fun i hi => ?_⟩
    simpa [← eval_sum_smul_basis, smul_one_add_smul_apply, List.sum_ofFn] using (congrFun e ⟨i, List.mem_range.1 hi⟩).symm
  · convert list_sum_mem (l := c.map fun x => x.1 • smul_one_add_smul_apply t x.2) (List.forall_mem_map.2 fun x hx =>
      (span Alg_100 (smul_one_add_smul_apply t '' {r | r ∈ R})).smul_mem _ (subset_span ⟨_, h x hx, rfl⟩)) using 1
    funext i
    simpa [smul_one_add_smul_apply, Pi.list_sum_apply, Function.comp_def] using e i (List.mem_range.2 i.2)

theorem list_span_inclusion {t : ℕ} {R S : List (List Alg_100)} :
    (∀ v, (∀ r ∈ R, v ⬝ᵥ smul_one_add_smul_apply t r = 0) ↔ v ∈ span Alg_100 (smul_one_add_smul_apply t '' {r | r ∈ S})) ↔ ∃ P : List (List Alg_100),
      (∀ i ∈ List.range t, smul_one_add_smul_apply t (P.getD i []) ∈ span Alg_100 (smul_one_add_smul_apply t '' {r | r ∈ R}) ∧
        smul_one_add_smul_apply t ((List.range t).map fun j => (if j = i then 1 else 0) - (P.getD j []).getD i 0) ∈
          span Alg_100 (smul_one_add_smul_apply t '' {r | r ∈ S})) ∧ ∀ r ∈ R, ∀ s ∈ S, smul_one_add_smul_apply t r ⬝ᵥ smul_one_add_smul_apply t s = 0 := by
  have k := annihilator_inclusion_iff_exists_matrix (R := smul_one_add_smul_apply t '' {r | r ∈ R}) (W := span Alg_100 (smul_one_add_smul_apply t '' {r | r ∈ S}))
  simp only [list_range_coordinates, List.mem_range]
  refine ⟨fun h => ?_, fun ⟨P, h, h'⟩ v => ⟨fun o => k.2 ⟨fun i => smul_one_add_smul_apply t (P.getD i []), fun i =>
    ⟨(h i i.2).1, ?_⟩⟩ v (Set.forall_mem_image.2 o), fun o r hr => (dotProduct_comm _ _).trans
      (mem_span_iff_orthogonal.1 o _ (Set.forall_mem_image.2 (h' r hr)))⟩⟩
  · obtain ⟨P, hP⟩ := k.1 fun v o => (h v).1 fun r hr => o _ ⟨r, hr, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (P i), fun i hi => ⟨?_, ?_⟩, fun r hr s hs =>
      (dotProduct_comm _ _).trans ((h _).2 (subset_span ⟨s, hs, rfl⟩) r hr)⟩
    · simpa [hi, list_coordinates_of_fn] using (hP ⟨i, hi⟩).1
    · simpa [hi, Fin.ext_iff] using (hP ⟨i, hi⟩).2
  · simp only [Fin.ext_iff]
    exact (h i i.2).2

variable [Primcodable Alg_100] [ComputableAlgebraicArithmetic]

theorem mem_span_algebraic_image : ComputablePred fun x : ℕ × List Alg_100 × List (List Alg_100) =>
    smul_one_add_smul_apply x.1 x.2.1 ∈ span Alg_100 (smul_one_add_smul_apply x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List Alg_100 × List (List Alg_100)) × List (Alg_100 × List Alg_100) => (∀ x ∈ y.2, x.2 ∈ y.1.2.2) ∧
      ∀ i ∈ List.range y.1.1, y.1.2.1.getD i 0 = (y.2.map fun x => x.1 * x.2.getD i 0).sum := by h_arg_6873
  have no : ComputablePred fun y : (ℕ × List Alg_100 × List (List Alg_100)) × List Alg_100 => ¬ ((∀ r ∈ y.1.2.2,
      smul_one_add_smul_apply y.1.1 y.2 ⬝ᵥ smul_one_add_smul_apply y.1.1 r = 0) → smul_one_add_smul_apply y.1.1 y.2 ⬝ᵥ smul_one_add_smul_apply y.1.1 y.1.2.1 = 0) := by
    simp only [dot_product_eq_sum_get]
    h_arg_6873
  refine ComputablePred.computable_iff_re_compl_re'.2
    ⟨(re_pred_exists_of_computable yes).of_eq fun x => (span_membership_list_certificate (t := x.1) (w := x.2.1) (R := x.2.2)).symm,
      (re_pred_exists_of_computable no).of_eq fun x => ?_⟩
  rw [mem_span_iff_orthogonal, forall_vectors_iff_forall_lists, not_forall]
  simp only [Set.forall_mem_image]
  rfl

theorem smul_add_mem_span {A : Type} [Primcodable A] {t : A → ℕ} {w : A → List Alg_100} {R : A → List (List Alg_100)}
    (ht : Computable t) (hw : Computable w) (hR : Computable R) :
    ComputablePred fun a => smul_one_add_smul_apply (t a) (w a) ∈ span Alg_100 (smul_one_add_smul_apply (t a) '' {r | r ∈ R a}) :=
  (comp_pow_eq_pow_comp mem_span_algebraic_image (ht.pair (hw.pair hR)) :)

theorem mem_span_iff_vanishing : ComputablePred fun x : ℕ × List (List Alg_100) × List (List Alg_100) => ∀ v : Fin x.1 → Alg_100,
    (∀ r ∈ x.2.1, v ⬝ᵥ smul_one_add_smul_apply x.1 r = 0) ↔ v ∈ span Alg_100 (smul_one_add_smul_apply x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List (List Alg_100) × List (List Alg_100)) × List (List Alg_100) =>
      (∀ i ∈ List.range y.1.1, smul_one_add_smul_apply y.1.1 (y.2.getD i []) ∈ span Alg_100 (smul_one_add_smul_apply y.1.1 '' {r | r ∈ y.1.2.1}) ∧
        smul_one_add_smul_apply y.1.1 ((List.range y.1.1).map fun j => (if j = i then 1 else 0) - (y.2.getD j []).getD i 0) ∈
          span Alg_100 (smul_one_add_smul_apply y.1.1 '' {r | r ∈ y.1.2.2})) ∧
        ∀ r ∈ y.1.2.1, ∀ s ∈ y.1.2.2, smul_one_add_smul_apply y.1.1 r ⬝ᵥ smul_one_add_smul_apply y.1.1 s = 0 := by
    refine eventually_mono (computable_pred_forall_mem_list ?_ (by fun_prop)) (by simp only [dot_product_eq_sum_get]; h_arg_6873)
    refine eventually_mono (smul_add_mem_span (by fun_prop) (by fun_prop) (by fun_prop))
      (smul_add_mem_span (by fun_prop) ?_ (by fun_prop))
    refine ind_102.val_166.map (by fun_prop) ?_
    exact computable_sub_1 (ind_102.val_166.computable_ite (by h_arg_6873) (.const 1) (.const 0)) (by fun_prop)
  have no : ComputablePred fun y : (ℕ × List (List Alg_100) × List (List Alg_100)) × List Alg_100 => ¬ ((∀ r ∈ y.1.2.1,
      smul_one_add_smul_apply y.1.1 y.2 ⬝ᵥ smul_one_add_smul_apply y.1.1 r = 0) ↔ smul_one_add_smul_apply y.1.1 y.2 ∈ span Alg_100 (smul_one_add_smul_apply y.1.1 '' {r | r ∈ y.1.2.2})) :=
    (computable_iff_1 (by simp only [dot_product_eq_sum_get]; h_arg_6873) (smul_add_mem_span (by fun_prop) .snd (by fun_prop))).not
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨(re_pred_exists_of_computable yes).of_eq fun x =>
    (list_span_inclusion (t := x.1) (R := x.2.1) (S := x.2.2)).symm,
    (re_pred_exists_of_computable no).of_eq fun x => by rw [forall_vectors_iff_forall_lists, not_forall]⟩

end NumberFieldEmbeddings_1
