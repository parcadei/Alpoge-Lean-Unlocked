module
public import P.ExistsResidueSpecialization_M66984
public import P.PowUnit_M60539
public import P.Core_M38654
public import P.UniformTestBounds_M18542

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform
variable {K : Type} [Field K] {M N P : Fin_101.{0} K}

theorem submodule_sum_unit (A : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (int_102.Sub.ext fun x => int_102.Sub.mem_matrix_preimage_iff.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (binary_map_apply_eq_sum _ _ _).trans (by simp))

theorem matrix_action_comp_left {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    arithmeticAction_1 W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ arithmeticAction_1 W t :=
  LinearMap.ext fun x => funext fun k => by simp [binary_map_apply_eq_sum, map_sum]

def FiniteRankMeasureHom.finite_rank_of_rel_le (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    FiniteRankMeasureHom M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  app_sup A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [int_102.Sub.val_sup_1, int_102.Sub.val_sup_1, Submodule.map_sup]
    rfl
  map_polynomial_action t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← matrix_action_comp_left, Submodule.map_comp]
    rfl
  exists_eval_growth_lipschitz {ι} _ A B h := by
    rw [← Fin_101.relative_rank_eq_sub h, ← Fin_101.relative_rank_eq_sub (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (rel ι A B h)
  app_bot ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [int_102.Sub.bot_val, int_102.Sub.bot_val, Submodule.map_bot]

section IteratedIdealBounds
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem lift_quotient_submodule_le_iff {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    int_102.lift_quotient_submodule A B S ≤ int_102.lift_quotient_submodule A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v wed_100 using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext wed_100
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2

theorem mem_lift_bottom_iff_rows_mem {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ int_102.lift_quotient_submodule A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  refine ⟨fun ⟨_, h0⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun ((Submodule.mem_bot K).1 h0) i),
    fun hB => ⟨fun i => int_102.Sub.le_iff_pointwise.1 h (hB i), (Submodule.mem_bot K).2 (funext fun i => ?_)⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).2 (hB i)

open Classical in
def basis_image_matrix (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem basis_matrix_action_apply {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => arithmeticAction_1 M.W (basis_image_matrix ι t) x (i, k)) = arithmeticAction_1 M.W t fun k => x (i, k) := by
  funext k
  simp only [binary_map_apply_eq_sum, basis_image_matrix, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

private def induced_quotient_map {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA (Fin_101.rel_ne_top_of_generic_fiberwise _ _)).W →ₗ[K] (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq P Q hQP (Fin_101.rel_ne_top_of_generic_fiberwise _ _)).W :=
  Submodule.mapQ _ _ ((arithmeticAction_1 M.W t).restrict fun _ hx => int_102.Sub.le_iff_pointwise.1 hA (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, hx, rfl⟩))
    fun _ hx => int_102.Sub.le_iff_pointwise.1 hB (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, hx, rfl⟩)

theorem finite_rank_comparison {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : FiniteRankMeasureHom (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA (Fin_101.rel_ne_top_of_generic_fiberwise _ _)) (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq P Q hQP (Fin_101.rel_ne_top_of_generic_fiberwise _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ int_102.lift_quotient_submodule P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ int_102.lift_quotient_submodule A B T.1, ((fun k => x ((), k)) - arithmeticAction_1 M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := induced_quotient_map hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ int_102.lift_quotient_submodule P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ int_102.lift_quotient_submodule A B S, ∀ i, ((fun k => x (i, k)) - arithmeticAction_1 M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v wed_100 using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext wed_100
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (int_102.Sub.le_iff_pointwise.1 hQP (hxy i)) (int_102.Sub.le_iff_pointwise.1 hA (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA (Fin_101.rel_ne_top_of_generic_fiberwise _ _)).Sub ι),
      int_102.lift_quotient_submodule P Q (S.1.map (F.compLeft ι)) = ((CompleteStrictRank.lift S).map (basis_image_matrix ι t) ⊔ Q.exists_complementary_rank_minor ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - arithmeticAction_1 M.W (basis_image_matrix ι t) y) (i, k)) = (fun k => x (i, k)) - arithmeticAction_1 M.W t fun k => y (i, k) :=
      fun y i => by rw [← basis_matrix_action_apply]; rfl
    rw [key, int_102.Sub.val_sup_1, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨y, hy, rfl⟩, _, int_102.Sub.mem_swapped_product_iff.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ int_102.Sub.mem_swapped_product_iff.1 hq i)⟩
  refine ⟨FiniteRankMeasureHom.finite_rank_of_rel_le F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [CompleteStrictRank.quotient_relation_eq_lift_relation]
  calc _ = M.rel ((CompleteStrictRank.lift S).map (basis_image_matrix ι t) ⊔ Q.exists_complementary_rank_minor ι) ((CompleteStrictRank.lift T).map (basis_image_matrix ι t) ⊔ Q.exists_complementary_rank_minor ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.rel_finset_sup_le_integral _ _ _).trans (M.rel_map_le _ _ _)
end IteratedIdealBounds

end Ari_102.weighted_atlas_transform
