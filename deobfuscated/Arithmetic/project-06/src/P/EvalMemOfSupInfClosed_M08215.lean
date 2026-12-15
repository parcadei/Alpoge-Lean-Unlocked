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
  ⟨block_subobject_mem v fun _ => (pure _).1, block_submodule_le_pow v fun _ => (pure _).2.1.trans (int_102.Sub.pow_unit_1 _).le⟩

omit pure in
theorem eval_map_int_eq_aeval (d : SubexponentialWeightedAction A ι) : d.eval V = ((is_unit_of_specialized_block_matrix d.v fun i => V (d.a i)) ⊓ exi_108 d.k ⊥).map d.p := by
  rw [SubexponentialWeightedAction.eval, cast_int_matrix_self, cast_int_matrix_self, cast_int_matrix_self]

theorem eval_mem_of_sup_inf_closed (d : SubexponentialWeightedAction A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := matrix_image_mem pure d.v d.a
  rw [eval_map_int_eq_aeval]
  exact ⟨T.matrix_mem_1 _ _ (T.subspace_correspondence_inf_matrix _ _ h.1 _ (T.bot_mem' _)), map_le_pow_of_le_pow _ (inf_le_left.trans h.2)⟩

theorem weighted_action_lattice_span (d : SubexponentialWeightedAction A ι) : T.exi_111 (T.exists_nsmul_mem_lattice_span (d.eval V)) =
    T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := matrix_image_mem pure d.v d.a
  have h₁ := lattice_span_inf d.k hX ho
  have h₂ := lattice_span_inf (fromRows d.k d.p) hX ho
  have h₃ := lattice_span_inf d.p (T.subspace_correspondence_inf_matrix d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← matrix_image_bot_eq_inf] at h₃
  rw [← mem_span_algebra_map, ← mem_span_algebra_map, eval_map_int_eq_aeval]
  linarith

def weighted_action_matrix (d : SubexponentialWeightedAction A ι) : matrix_index_type T ι := matrix_index_of_subobject (d.eval V) (eval_mem_of_sup_inf_closed pure d).1 (eval_mem_of_sup_inf_closed pure d).2

theorem weighted_action_gen_fst (a : A) : (weighted_action_matrix pure (SubexponentialWeightedAction.gen a)).1 = V a := by
  change T.exists_nsmul_mem_lattice_span _ = _
  rw [SubexponentialWeightedAction.eval_gen, invariant_iff_forall_mem (pure a)]

theorem weighted_action_inf (d d' : SubexponentialWeightedAction A ι) : weighted_action_matrix pure (d.log_quadratic_bound d') = weighted_action_matrix pure d ⊓ weighted_action_matrix pure d' := by
  refine Subtype.ext ?_
  change T.exists_nsmul_mem_lattice_span _ = T.exists_nsmul_mem_lattice_span _ ⊓ T.exists_nsmul_mem_lattice_span _
  rw [SubexponentialWeightedAction.eval_inf, lattice_span_inf_1 (eval_mem_of_sup_inf_closed pure d).1 (eval_mem_of_sup_inf_closed pure d).2 (eval_mem_of_sup_inf_closed pure d').1 (eval_mem_of_sup_inf_closed pure d').2]

theorem weighted_action_map (t : Matrix κ ι ℤ) (d : SubexponentialWeightedAction A ι) : weighted_action_matrix pure (d.map t) = binary_polynomial_map t (weighted_action_matrix pure d) := by
  refine Subtype.ext ?_
  change T.exists_nsmul_mem_lattice_span _ = T.exists_nsmul_mem_lattice_span (Sub.map t (T.exists_nsmul_mem_lattice_span _))
  rw [SubexponentialWeightedAction.ring_expr_eval_map, cast_int_matrix_self, lattice_span_map t (eval_mem_of_sup_inf_closed pure d).1 (eval_mem_of_sup_inf_closed pure d).2]
end

theorem controlled_product_le_of_monotone_val_preserving (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    Con_101.is_term_conditional_prod (S.map t : M.Sub κ) (S'.map t) ≤ Con_101.is_term_conditional_prod S S' :=
  (le_add_of_nonneg_right (Con_101.controlled_product_nonneg_1 _ _)).trans (Fin_101.matrix_map_controlled_product t S S')

theorem generation_of_principal_parts (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.PrincipalPartBasis (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v fun i => V (a i))) = Fin_101.eta_100 (matrix_subspace v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → matrix_index_type T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.exi_111 (f ι S).1 = Fin_101.eta_100 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (cast_int_matrix ℚ t)) = binary_polynomial_map t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → matrix_index_type T ι → Prop := fun ι _ S X =>
    ∃ d : SubexponentialWeightedAction A ι, d.eval U = S ∧ weighted_action_matrix pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.exi_111 (T.exists_nsmul_mem_lattice_span (d.eval V)) = Fin_101.eta_100 (M := M) (d.eval U)
    rw [weighted_action_lattice_span pure, SubexponentialWeightedAction.exists_unit_subobject_bound, rk, rk, integral_matrix_block_compatibility, integral_matrix_block_compatibility]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.log_quadratic_bound d', SubexponentialWeightedAction.eval_inf U d d', weighted_action_inf pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ Con_101.is_algebraic_of_mem_adjoin_1 {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, mab_100⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := SubexponentialWeightedAction.exists_eval_of_generated_sublattice top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, mab_100⟩
  choose f ext lift_eq_theta_ratio h_arg_4825 using fun (ι : Type) [Fintype ι] => Con_101.formally_etale_derivation_extension (val_eq ι) (inf ι) (dense ι)
  have exists_eval_growth_lipschitz : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), Con_101.is_term_conditional_prod (f ι S) (f ι S') ≤ Con_101.is_term_conditional_prod S S' := fun ι _ =>
    Con_101.controlled_product_le_of_monotone_val_preserving (Monotone.of_map_inf (h_arg_4825 ι)) (lift_eq_theta_ratio ι)
  refine ⟨f, fun a => ?_, lift_eq_theta_ratio, h_arg_4825, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨SubexponentialWeightedAction.gen a, SubexponentialWeightedAction.eval_gen U a, rfl⟩, weighted_action_gen_fst]
  · refine Con_101.lattice_lipschitz_estimate (dense ι) (fun _ _ => (exists_eval_growth_lipschitz κ _ _).trans (controlled_product_le_of_monotone_val_preserving ..))
      (fun _ _ => (controlled_product_binary_polynomial_map_le ..).trans (exists_eval_growth_lipschitz ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, SubexponentialWeightedAction.ring_expr_eval_map U t d, rfl⟩, weighted_action_map]

end FiniteMatrix_5
end Ari_102
