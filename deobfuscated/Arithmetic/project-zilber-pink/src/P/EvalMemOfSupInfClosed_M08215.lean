module
public import P.LogQuadraticBound_M35134
public import P.RelPowNeTop_M33814
public import P.Core_M09732

@[expose] public section

noncomputable section
namespace Ari_102
namespace FiniteMatrix_5
open int_102 int_102.Sub Matrix Closed_1

variable {M : Fin_101.{0} ℚ} {T : Closed_1} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.PrincipalPartBasis (V a))
include pure

theorem matrix_image_mem {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (is_unit_of_specialized_block_matrix v fun i => V (a i)) ∈ T.C ρ ∧ (is_unit_of_specialized_block_matrix v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨Finset.sup_induction (T.bot_mem' ρ) (fun _ h _ => (T.C ρ).sup_mem h) fun i _ =>
    T.matrix_mem_1 _ _ (pure (a i)).1, block_submodule_le_pow v fun i => (pure (a i)).2.1.trans_eq (Closed_1.pow_unit_1 _)⟩

omit pure in
theorem eval_map_int_eq_aeval (d : SubexponentialWeightedAction A ι) : d.eval V = ((is_unit_of_specialized_block_matrix d.v fun i => V (d.a i)) ⊓ exi_108 d.k ⊥).map d.p := by
  simp only [SubexponentialWeightedAction.eval, cast_int_matrix_self]

theorem eval_mem_of_sup_inf_closed (d : SubexponentialWeightedAction A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  obtain ⟨hC, ho⟩ := matrix_image_mem pure d.v d.a
  exact eval_map_int_eq_aeval d ▸ ⟨T.matrix_mem_1 _ _ (T.subspace_correspondence_inf_matrix _ _ hC _ (T.bot_mem' _)),
    map_le_pow_of_le_pow _ (inf_le_left.trans ho)⟩

theorem weighted_action_lattice_span (d : SubexponentialWeightedAction A ι) : T.exi_111 (T.exists_nsmul_mem_lattice_span (d.eval V)) =
    T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := matrix_image_mem pure d.v d.a
  have h₁ := lattice_span_inf (fromRows d.k d.p) hC ho
  have h₂ := lattice_span_inf d.k hC ho
  simp only [mem_span_algebra_map, matrix_image_bot_eq_inf, ← inf_assoc] at h₁ h₂
  rw [eval_map_int_eq_aeval]
  linarith [lattice_span_inf d.p (T.subspace_correspondence_inf_matrix d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

def weighted_action_matrix (d : SubexponentialWeightedAction A ι) : matrix_index_type T ι := matrix_index_of_subobject (d.eval V) (eval_mem_of_sup_inf_closed pure d).1 (eval_mem_of_sup_inf_closed pure d).2

theorem weighted_action_gen_fst (a : A) : (weighted_action_matrix pure (SubexponentialWeightedAction.gen a)).1 = V a :=
  (congrArg T.exists_nsmul_mem_lattice_span (SubexponentialWeightedAction.eval_gen V a)).trans (invariant_iff_forall_mem (pure a))

theorem weighted_action_inf (d d' : SubexponentialWeightedAction A ι) : weighted_action_matrix pure (d.log_quadratic_bound d') = weighted_action_matrix pure d ⊓ weighted_action_matrix pure d' :=
  Subtype.ext <| (congrArg T.exists_nsmul_mem_lattice_span (SubexponentialWeightedAction.eval_inf V d d')).trans <|
    lattice_span_inf_1 (eval_mem_of_sup_inf_closed pure d).1 (eval_mem_of_sup_inf_closed pure d).2 (eval_mem_of_sup_inf_closed pure d').1 (eval_mem_of_sup_inf_closed pure d').2

theorem weighted_action_map (t : Matrix κ ι ℤ) (d : SubexponentialWeightedAction A ι) : weighted_action_matrix pure (d.map t) = binary_polynomial_map t (weighted_action_matrix pure d) := by
  refine Subtype.ext ((congrArg T.exists_nsmul_mem_lattice_span ((SubexponentialWeightedAction.ring_expr_eval_map V t d).trans ?_)).trans
    (lattice_span_map t (eval_mem_of_sup_inf_closed pure d).1 (eval_mem_of_sup_inf_closed pure d).2).symm)
  rw [cast_int_matrix_self]
end

theorem controlled_product_le_of_monotone_val_preserving (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    Con_101.is_term_conditional_prod (S.map t : M.Sub κ) (S'.map t) ≤ Con_101.is_term_conditional_prod S S' :=
  Con_101.controlled_product_with_indicator_map_le (fun _ _ => int_102.Sub.map_monomial_1 t)
    (fun X Y h => by
      show Fin_101.eta_100 _ - Fin_101.eta_100 _ ≤ Fin_101.eta_100 _ - Fin_101.eta_100 _
      linarith [Fin_101.weight_eq_map_add_inf_ker t X, Fin_101.weight_eq_map_add_inf_ker t Y, Fin_101.ratio_multiplier_mono (inf_le_inf_right (exi_108 t (⊥ : M.Sub κ)) h)]) S S'

private theorem matrix_subspace_eq_rational_image {ρ μ : Type} [Fintype ρ] [Fintype μ] (v : Matrix ρ μ ℤ) (W : μ → M.Sub Unit) :
    matrix_subspace v W = is_unit_of_specialized_block_matrix (cast_int_matrix ℚ v) W := by rw [Fin_101.column_gradient_estimate]; rfl

theorem generation_of_principal_parts (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.PrincipalPartBasis (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v fun i => V (a i))) = Fin_101.eta_100 (matrix_subspace v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → matrix_index_type T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.exi_111 (f ι S).1 = Fin_101.eta_100 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (cast_int_matrix ℚ t)) = binary_polynomial_map t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ Con_101.is_algebraic_of_mem_adjoin_1 {S | ∃ d : SubexponentialWeightedAction A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, mab_100⟩ => ⟨SubexponentialWeightedAction.exists_eval_of_generated_sublattice top hB, mab_100⟩
  have key (ι : Type) [Fintype ι] : ∃ f : M.Sub ι → matrix_index_type T ι, (∀ d : SubexponentialWeightedAction A ι, f (d.eval U) = weighted_action_matrix pure d) ∧
      (∀ S, Con_101.val (f S) = Con_101.val S) ∧ ∀ S S', f (S ⊓ S') = f S ⊓ f S' := by
    obtain ⟨f, ext, val, inf⟩ := Con_101.formally_etale_derivation_extension (L := M.Sub ι) (L' := matrix_index_type T ι)
      (P := fun S X => ∃ d : SubexponentialWeightedAction A ι, d.eval U = S ∧ weighted_action_matrix pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.exi_111 (T.exists_nsmul_mem_lattice_span _) = Fin_101.eta_100 _
        rw [weighted_action_lattice_span pure, SubexponentialWeightedAction.exists_unit_subobject_bound U d, rk, rk, matrix_subspace_eq_rational_image, matrix_subspace_eq_rational_image])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.log_quadratic_bound d', SubexponentialWeightedAction.eval_inf U d d', weighted_action_inf pure d d'⟩)
      (fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, mab_100⟩ => ⟨B, ⟨_, d, hd, rfl⟩, mab_100⟩)
    exact ⟨f, fun d => ext _ _ ⟨d, rfl, rfl⟩, val, inf⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) :
      Con_101.is_term_conditional_prod ((key ι).choose S) ((key ι).choose S') = Con_101.is_term_conditional_prod S S' := by
    obtain ⟨-, val, inf⟩ := (key ι).choose_spec
    simp only [Con_101.distance_eq_val_sub_meet, ← inf, val]
  refine ⟨fun ι _ => (key ι).choose, fun a => ?_, fun ι _ => (key ι).choose_spec.2.1,
    fun ι _ => (key ι).choose_spec.2.2, fun ι κ _ _ t S => Con_101.lattice_lipschitz_estimate (dense ι)
      (fun X Y => (iso κ _ _).trans_le (controlled_product_le_of_monotone_val_preserving _ X Y)) (fun X Y => (controlled_product_binary_polynomial_map_le t _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · dsimp only
    rw [← SubexponentialWeightedAction.eval_gen U a, (key Unit).choose_spec.1, weighted_action_gen_fst]
  · rintro _ ⟨d, rfl⟩
    rw [← SubexponentialWeightedAction.ring_expr_eval_map, (key κ).choose_spec.1, (key ι).choose_spec.1, weighted_action_map]

end FiniteMatrix_5
end Ari_102
