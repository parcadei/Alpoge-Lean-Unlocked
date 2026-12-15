module

public import P.RatioMultiplierMono_M87874

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.MatrixMeasure_10
universe u
open int_102 int_102.Sub Fin_101

section Elements
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι : Type} [Fintype ι]

theorem transform_submodule_mono (f : M.admissible_endomorphisms) {A B : M.Sub ι} (h : A ≤ B) : A.transform_submodule f ≤ B.transform_submodule f :=
  (int_102.Sub.transform_submodule_galois_connection f).monotone_l h

theorem transform_submodule_neg (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (-f) = A.transform_submodule f := by
  refine int_102.Sub.ext fun y => ?_
  simp only [int_102.Sub.mem_transform_submodule_iff]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem transform_mul_le_transform (f g : M.admissible_endomorphisms) :
    (⊤ : M.Sub ι).transform_submodule (f * g) ≤ (⊤ : M.Sub ι).transform_submodule f :=
  (int_102.Sub.transform_submodule_mul f g ⊤).trans_le (transform_submodule_mono f le_top)

theorem transform_top_eq_bot_iff {f : M.admissible_endomorphisms} : (⊤ : M.Sub Unit).transform_submodule f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ int_102.Sub.transform_zero _⟩
  have hw :=
    int_102.Sub.subobject_le_iff.1 h.le _ (int_102.Sub.mem_transform_submodule_iff.2 ⟨fun _ : Unit => w, int_102.Sub.subfield_condition_top _, rfl⟩)
  exact congrFun (int_102.Sub.mem_bot_of_empty_variables.1 hw) ()

theorem transform_top_eq_power (f : M.admissible_endomorphisms) :
    (⊤ : M.Sub ι).transform_submodule f = ((⊤ : M.Sub Unit).transform_submodule f).pow ι := by
  simpa using int_102.Sub.transform_submodule_pow (ι := ι) f ⊤

theorem idempotent_fixes_image {e : M.admissible_endomorphisms} (he : e * e = e) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).transform_submodule e).1) (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem orthogonal_endomorphism_kills_image {e e' : M.admissible_endomorphisms} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).transform_submodule e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem transformed_top_complement {e e' : M.admissible_endomorphisms} (he : e * e = e) (lie_bracket_eq_zero_of_ne : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).transform_submodule (e + e') = (⊤ : M.Sub ι).transform_submodule e ⊔ (⊤ : M.Sub ι).transform_submodule e' ∧
      (⊤ : M.Sub ι).transform_submodule e ⊓ (⊤ : M.Sub ι).transform_submodule e' = ⊥ := by
  refine ⟨le_antisymm (int_102.Sub.transform_add_le_sup _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine int_102.Sub.subobject_le_iff.2 fun x hx => ?_
  · exact int_102.Sub.mem_transform_submodule_iff.2 ⟨x, int_102.Sub.subfield_condition_top _, funext fun i => by
      simp [idempotent_fixes_image he hx, orthogonal_endomorphism_kills_image h' hx]⟩
  · exact int_102.Sub.mem_transform_submodule_iff.2 ⟨x, int_102.Sub.subfield_condition_top _, funext fun i => by
      simp [idempotent_fixes_image lie_bracket_eq_zero_of_ne hx, orthogonal_endomorphism_kills_image h hx]⟩
  · rw [int_102.Sub.mem_inf_iff_1] at hx
    exact int_102.Sub.mem_bot_of_empty_variables.2 (funext fun i =>
      (idempotent_fixes_image he hx.1 i).symm.trans (orthogonal_endomorphism_kills_image h hx.2 i))

theorem map_matrix_inf {f : M.admissible_endomorphisms} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ transform_submodule_2 f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (int_102.Sub.subobject_le_iff.2 fun x hx => int_102.Sub.mem_bot_of_empty_variables.2 (funext fun i => hf ?_))
  rw [int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_transform_iff, int_102.Sub.mem_bot_of_empty_variables] at hx
  simpa using congrFun hx.2 i

theorem exists_endomorphism_graph (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.admissible_endomorphisms, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy => by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc h_loc_8932 using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w => c w (.inr ())
      map_add' := fun a b => by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [h_loc_8932])
      map_smul' := fun r a => by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [h_loc_8932]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x =>
    ⟨fun hx => uniq x hx _ (hc _) (h_loc_8932 _).symm, fun hx => by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(h_loc_8932 _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem map_lattice_product_fst (f : M.admissible_endomorphisms) : (lattice_product_comparison f).map (complexity_select_option R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (int_102.Sub.subobject_le_iff.2 fun y _ =>
    int_102.Sub.mem_map_reindex_iff.2 ⟨Sum.elim y fun _ => f.1 (y ()), int_102.mem_block_constraint_iff.2 rfl, rfl⟩)

theorem graph_intersection_eq_difference_kernel (f g : M.admissible_endomorphisms) :
    (lattice_product_comparison f ⊓ lattice_product_comparison g).map (complexity_select_option R Sum.inl) = (⊥ : M.Sub Unit).transform_submodule_2 (f - g) := by
  refine int_102.Sub.ext fun y => ?_
  rw [int_102.Sub.mem_map_reindex_iff, int_102.Sub.mem_transform_iff, int_102.Sub.mem_bot_of_empty_variables]
  simp only [int_102.Sub.mem_inf_iff_1, int_102.mem_block_constraint_iff]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ => show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section h_arg_10039
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]

theorem sup_bound_le_add (A B : M.Sub ι) : eta_100 (A ⊔ B) ≤ eta_100 A + eta_100 B := by
  linarith [weight_sup_add_weight_inf A B, subspace_measure_nonneg_1 (A ⊓ B)]

theorem bounded_ratio_of_endomorphism (f : M.toint_102.admissible_endomorphisms) (S : M.Sub ι) : eta_100 (M := M) (S.transform_submodule f) ≤ eta_100 S := by
  linarith [submodule_measure_eq_image_add_kernel f S, subspace_measure_nonneg_1 (S ⊓ int_102.Sub.transform_submodule_2 f ⊥)]

theorem measure_map_injective {f : M.toint_102.admissible_endomorphisms} (hf : Function.Injective f.1) (S : M.Sub ι) :
    eta_100 (M := M) (S.transform_submodule f) = eta_100 S := by
  simpa [map_matrix_inf hf, bottom_weight_eq_zero] using (submodule_measure_eq_image_add_kernel f S).symm

theorem measure_map_inl {f : M.toint_102.admissible_endomorphisms} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ lattice_product_comparison f) :
    eta_100 (G.map (complexity_select_option R Sum.inl) : M.Sub Unit) = eta_100 G := by
  have hk : G ⊓ int_102.Sub.exi_108 (complexity_select_option R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (int_102.Sub.subobject_le_iff.2 fun x hx => int_102.Sub.mem_bot_of_empty_variables.2 ?_)
    rw [int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_bot_of_empty_variables] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := int_102.mem_block_constraint_iff.1 (int_102.Sub.subobject_le_iff.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [weight_eq_map_add_inf_ker (complexity_select_option R Sum.inl) G, hk, bottom_weight_eq_zero, add_zero]

theorem rank_comparison_eq_multiplier (f : M.toint_102.admissible_endomorphisms) : eta_100 (M := M) (lattice_product_comparison f) = M.paired_integrals_eq_diagonal := by
  rw [← measure_map_inl (le_refl (lattice_product_comparison f)), map_lattice_product_fst]
  rfl

theorem exists_period_cover_and_split_embedding (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : eta_100 (Γ.map (complexity_select_option R Sum.inl) : M.Sub Unit) = M.paired_integrals_eq_diagonal)
    (h₂ : eta_100 Γ = M.paired_integrals_eq_diagonal) : ∃ f : M.toint_102.admissible_endomorphisms, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have exists_det_difference_representation : Γ ⊓ int_102.Sub.exi_108 (complexity_select_option R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    (eq_of_le_of_rank_ge bot_le (by rw [bottom_weight_eq_zero]; linarith [weight_eq_map_add_inf_ker (complexity_select_option R Sum.inl) Γ])).symm
  refine exists_endomorphism_graph (M := M.toint_102) Γ (fun w => ?_) (fun x hx h0 => ?_)
  · obtain ⟨x, hx, hxw⟩ := int_102.Sub.mem_map_reindex_iff.1 (int_102.Sub.subobject_le_iff.1
      (eq_of_le_of_rank_ge le_top h₁.ge).ge _ (int_102.Sub.subfield_condition_top fun _ : Unit => w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := int_102.Sub.subobject_le_iff.1 exists_det_difference_representation.le x
      (int_102.Sub.mem_inf_iff_1.2 ⟨hx, int_102.Sub.mem_selection_preimage_iff.2 (int_102.Sub.mem_bot_of_empty_variables.2 (funext fun _ => h0))⟩)
    exact congrFun (int_102.Sub.mem_bot_of_empty_variables.1 hx') _

theorem controlled_product_of_endomorphism (f g : M.toint_102.admissible_endomorphisms) : Con_101.is_term_conditional_prod (L := M.Sub (Unit ⊕ Unit)) (lattice_product_comparison f) (lattice_product_comparison g) =
    2 * eta_100 ((⊤ : M.Sub Unit).transform_submodule (f - g) : M.Sub Unit) := by
  have hA := graph_intersection_eq_difference_kernel f g ▸ measure_map_inl (G := lattice_product_comparison f ⊓ lattice_product_comparison g) inf_le_left
  have hk := submodule_measure_eq_image_add_kernel (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : eta_100 (⊤ : M.Sub Unit) = M.paired_integrals_eq_diagonal := rfl
  rw [Con_101.is_term_conditional_prod, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
  linarith [weight_sup_add_weight_inf (lattice_product_comparison f) (lattice_product_comparison g), rank_comparison_eq_multiplier f, rank_comparison_eq_multiplier g]

theorem ratio_multiplier_add_sub (f g : M.toint_102.admissible_endomorphisms) (S : M.Sub ι) :
    Con_101.rel (S.transform_submodule f : M.Sub ι) (S.transform_submodule g) ≤
    Fintype.card ι * eta_100 ((⊤ : M.Sub Unit).transform_submodule (f - g) : M.Sub Unit) := by
  have hAB : (S.transform_submodule f : M.Sub ι) ≤ S.transform_submodule g ⊔ (⊤ : M.Sub ι).transform_submodule (f - g) := by
    simpa using (int_102.Sub.transform_add_le_sup g (f - g) S).trans (sup_le_sup_left (transform_submodule_mono _ le_top) _)
  have hC := matrix_bounds_of_pow (M := M) (ι := ι) ((⊤ : M.Sub Unit).transform_submodule (f - g))
  rw [← transform_top_eq_power] at hC
  rw [Con_101.rel, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
  linarith [weight_sup_add_weight_inf (S.transform_submodule f : M.Sub ι) (S.transform_submodule g), ratio_multiplier_mono (sup_le hAB le_sup_left),
    sup_bound_le_add (S.transform_submodule g : M.Sub ι) ((⊤ : M.Sub ι).transform_submodule (f - g))]

theorem exists_ultralimit_functional (f : ℕ → M.toint_102.admissible_endomorphisms)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, eta_100 (Sub.transform_submodule (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toint_102.admissible_endomorphisms,
      Tendsto (fun n => eta_100 (Sub.transform_submodule (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := Con_101.exists_ultralimit_functional (fun n => (lattice_product_comparison (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by simp only [controlled_product_of_endomorphism]; linarith [hN m hm n hn]⟩
  have hm : eta_100 (⊤ : M.Sub Unit) = M.paired_integrals_eq_diagonal := rfl
  have hd : ∀ n, |M.paired_integrals_eq_diagonal - eta_100 Γ| ≤ Con_101.is_term_conditional_prod (L := M.Sub (Unit ⊕ Unit)) (lattice_product_comparison (f n)) Γ :=
    fun n => by simpa [val_eq_ratio_multiplier, rank_comparison_eq_multiplier] using Con_101.abs_val_sub_le_controlled_product (lattice_product_comparison (f n)) Γ
  have hd' : ∀ n, M.paired_integrals_eq_diagonal - eta_100 (Γ.map (complexity_select_option R Sum.inl) : M.Sub Unit) ≤
      Con_101.is_term_conditional_prod (L := M.Sub (Unit ⊕ Unit)) (lattice_product_comparison (f n)) Γ := fun n => by
    have h1 := controlled_product_with_indicator_map_le_1 (complexity_select_option R Sum.inl) (lattice_product_comparison (f n)) Γ
    rw [map_lattice_product_fst, relative_value_eq_sub_of_le le_top] at h1
    linarith
  have e₂ : eta_100 Γ = M.paired_integrals_eq_diagonal := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : eta_100 (Γ.map (complexity_select_option R Sum.inl) : M.Sub Unit) = M.paired_integrals_eq_diagonal :=
    le_antisymm (ratio_multiplier_mono le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := exists_period_cover_and_split_embedding Γ e₁ e₂
  have h_loc_1107 : lattice_product_comparison g = Γ := int_102.Sub.ext fun x => by rw [int_102.mem_block_constraint_iff, hg]
  exact ⟨g, by simpa [← h_loc_1107, controlled_product_of_endomorphism] using hΓ.div_const 2⟩
end h_arg_10039

end Ari_102.MatrixMeasure_10
