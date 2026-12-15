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
  (transform_submodule_galois_connection f).monotone_l h

theorem transform_submodule_neg (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (-f) = A.transform_submodule f := by
  have le : ∀ g : M.admissible_endomorphisms, A.transform_submodule (-g) ≤ A.transform_submodule g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.transform_submodule g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem transform_mul_le_transform (f g : M.admissible_endomorphisms) : (⊤ : M.Sub ι).transform_submodule (f * g) ≤ (⊤ : M.Sub ι).transform_submodule f := by
  rw [transform_submodule_mul]
  exact transform_submodule_mono f le_top

theorem transform_top_eq_bot_iff {f : M.admissible_endomorphisms} : (⊤ : M.Sub Unit).transform_submodule f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ transform_zero ⊤⟩
  exact congrFun (mem_bot_of_empty_variables.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem transform_top_eq_power (f : M.admissible_endomorphisms) : (⊤ : M.Sub ι).transform_submodule f = ((⊤ : M.Sub Unit).transform_submodule f).pow ι := by
  rw [← transform_submodule_pow, mul_pow_factorization]

theorem idempotent_fixes_image {e : M.admissible_endomorphisms} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).transform_submodule e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem orthogonal_endomorphism_kills_image {e e' : M.admissible_endomorphisms} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).transform_submodule e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem transformed_top_complement {e e' : M.admissible_endomorphisms} (he : e * e = e) (lie_bracket_eq_zero_of_ne : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).transform_submodule (e + e') = (⊤ : M.Sub ι).transform_submodule e ⊔ (⊤ : M.Sub ι).transform_submodule e' ∧
      (⊤ : M.Sub ι).transform_submodule e ⊓ (⊤ : M.Sub ι).transform_submodule e' = ⊥ := by
  refine ⟨le_antisymm (transform_add_le_sup e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => mem_bot_of_empty_variables.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using transform_mul_le_transform (ι := ι) (e + e') e
  · simpa only [add_mul, lie_bracket_eq_zero_of_ne, h, zero_add] using transform_mul_le_transform (ι := ι) (e + e') e'
  · exact (idempotent_fixes_image he hx.1 i).symm.trans (orthogonal_endomorphism_kills_image h hx.2 i)

theorem map_matrix_inf {f : M.admissible_endomorphisms} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ transform_submodule_2 f ⊥ = ⊥ :=
  bot_unique fun _ hx => mem_bot_of_empty_variables.2 <| funext fun i =>
    hf ((congrFun (mem_bot_of_empty_variables.1 (mem_transform_iff.1 hx.2)) i).trans (map_zero f.1).symm)

theorem exists_endomorphism_graph (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.admissible_endomorphisms, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have sta_101 : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact sta_101 ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem map_lattice_product_fst (f : M.admissible_endomorphisms) : (lattice_product_comparison f).map (complexity_select_option R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => mem_map_reindex_iff.2 ⟨Sum.elim y fun _ => f.1 (y ()), mem_block_constraint_iff.2 rfl, rfl⟩

theorem graph_intersection_eq_difference_kernel (f g : M.admissible_endomorphisms) :
    (lattice_product_comparison f ⊓ lattice_product_comparison g).map (complexity_select_option R Sum.inl) = (⊥ : M.Sub Unit).transform_submodule_2 (f - g) := by
  refine Sub.ext fun y => mem_map_reindex_iff.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_bot_of_empty_variables.2 (funext fun _ => sub_eq_zero.2 ((mem_block_constraint_iff.1 hx.1).symm.trans (mem_block_constraint_iff.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨mem_block_constraint_iff.2 rfl, mem_block_constraint_iff.2
      (sub_eq_zero.1 (congrFun (mem_bot_of_empty_variables.1 (mem_transform_iff.1 hy)) ()))⟩, rfl⟩
end Elements

section h_arg_10039
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]

theorem sup_bound_le_add (A B : M.Sub ι) : eta_100 (A ⊔ B) ≤ eta_100 A + eta_100 B := by
  linarith [weight_sup_add_weight_inf A B, subspace_measure_nonneg_1 (A ⊓ B)]

theorem bounded_ratio_of_endomorphism (f : M.toint_102.admissible_endomorphisms) (S : M.Sub ι) : eta_100 (M := M) (S.transform_submodule f) ≤ eta_100 S := by
  linarith [submodule_measure_eq_image_add_kernel f S, subspace_measure_nonneg_1 (M := M) (S ⊓ transform_submodule_2 f ⊥)]

theorem measure_map_injective {f : M.toint_102.admissible_endomorphisms} (hf : Function.Injective f.1) (S : M.Sub ι) :
    eta_100 (M := M) (S.transform_submodule f) = eta_100 S := by
  rw [submodule_measure_eq_image_add_kernel f S, map_matrix_inf hf, bottom_weight_eq_zero, add_zero]

theorem exists_period_cover_and_split_embedding (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : eta_100 (Γ.map (complexity_select_option R Sum.inl) : M.Sub Unit) = M.paired_integrals_eq_diagonal)
    (h₂ : eta_100 Γ = M.paired_integrals_eq_diagonal) : ∃ f : M.toint_102.admissible_endomorphisms, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have exists_theta_mem_mul_with_smul_identity : (Γ.map (complexity_select_option R Sum.inl) : M.Sub Unit) = ⊤ := CompleteValuedLattice.eq_top_of_le_val (L := M.Sub Unit) h₁.ge
  have split := weight_eq_map_add_inf_ker (complexity_select_option R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    CompleteValuedLattice.eq_bot_of_val_nonpos_1 (L := M.Sub (Unit ⊕ Unit)) (by rw [val_eq_ratio_multiplier]; linarith)
  refine exists_endomorphism_graph Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := mem_map_reindex_iff.1 (exists_theta_mem_mul_with_smul_identity.ge (subfield_condition_top fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (mem_bot_of_empty_variables.1 (ker.le ⟨hx, mem_selection_preimage_iff.2 (mem_bot_of_empty_variables.2 (funext fun _ => h))⟩)) _

theorem measure_map_inl {f : M.toint_102.admissible_endomorphisms} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ lattice_product_comparison f) :
    eta_100 (G.map (complexity_select_option R Sum.inl) : M.Sub Unit) = eta_100 G := by
  have ker : G ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (mem_bot_of_empty_variables.1 (mem_selection_preimage_iff.1 hx.2)) ()
    refine mem_bot_of_empty_variables.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [mem_block_constraint_iff.1 (h hx.1), fst, map_zero]; rfl)
  rw [weight_eq_map_add_inf_ker (complexity_select_option R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, bottom_weight_eq_zero, add_zero]

theorem rank_comparison_eq_multiplier (f : M.toint_102.admissible_endomorphisms) : eta_100 (M := M) (lattice_product_comparison f) = M.paired_integrals_eq_diagonal := by
  rw [← measure_map_inl le_rfl, map_lattice_product_fst, Fin_101.paired_integrals_eq_diagonal]

theorem controlled_product_of_endomorphism (f g : M.toint_102.admissible_endomorphisms) : Con_101.is_term_conditional_prod (L := M.Sub (Unit ⊕ Unit)) (lattice_product_comparison f) (lattice_product_comparison g) =
    2 * eta_100 ((⊤ : M.Sub Unit).transform_submodule (f - g) : M.Sub Unit) := by
  have meet := measure_map_inl (M := M) (inf_le_left : lattice_product_comparison f ⊓ lattice_product_comparison g ≤ lattice_product_comparison f)
  have sym_101 := weight_sup_add_weight_inf (M := M) (lattice_product_comparison f) (lattice_product_comparison g)
  have rank := submodule_measure_eq_image_add_kernel (f - g) (⊤ : M.Sub Unit)
  rw [graph_intersection_eq_difference_kernel] at meet
  rw [rank_comparison_eq_multiplier, rank_comparison_eq_multiplier, Fin_101.paired_integrals_eq_diagonal] at sym_101
  rw [top_inf_eq] at rank
  rw [Con_101.is_term_conditional_prod, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
  linarith

theorem ratio_multiplier_add_sub (f g : M.toint_102.admissible_endomorphisms) (S : M.Sub ι) : Con_101.rel (S.transform_submodule f : M.Sub ι) (S.transform_submodule g) ≤
    Fintype.card ι * eta_100 ((⊤ : M.Sub Unit).transform_submodule (f - g) : M.Sub Unit) := by
  have le : S.transform_submodule f ≤ S.transform_submodule g ⊔ (⊤ : M.Sub ι).transform_submodule (f - g) := by
    have := transform_add_le_sup g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (transform_submodule_mono _ le_top) _)
  have := (ratio_multiplier_mono (M := M) (sup_le le le_sup_left)).trans (sup_bound_le_add _ _)
  rw [transform_top_eq_power, matrix_bounds_of_pow] at this
  rw [Con_101.rel_eq_val_sup_sub, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
  linarith

theorem exists_ultralimit_functional (f : ℕ → M.toint_102.admissible_endomorphisms)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, eta_100 (Sub.transform_submodule (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toint_102.admissible_endomorphisms, Tendsto (fun n => eta_100 (Sub.transform_submodule (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := Con_101.exists_ultralimit_functional (L := M.Sub (Unit ⊕ Unit)) (fun n => lattice_product_comparison (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [controlled_product_of_endomorphism (f m) (f n), hN m hm n hn]
  have length : eta_100 Γ = M.paired_integrals_eq_diagonal := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [val_eq_ratio_multiplier, rank_comparison_eq_multiplier] using Con_101.abs_val_sub_le_controlled_product (L := M.Sub _) (lattice_product_comparison (f n)) Γ
  have exists_theta_mem_mul_with_smul_identity : eta_100 (Γ.map (complexity_select_option R Sum.inl) : M.Sub Unit) = M.paired_integrals_eq_diagonal := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (controlled_product_with_indicator_map_le_1 (complexity_select_option R Sum.inl) _ Γ))).symm
    rw [map_lattice_product_fst]
    exact Con_101.abs_val_sub_le_controlled_product (L := M.Sub Unit) ⊤ (Γ.map (complexity_select_option R Sum.inl))
  obtain ⟨g, hg⟩ := exists_period_cover_and_split_embedding Γ exists_theta_mem_mul_with_smul_identity length
  obtain rfl : Γ = lattice_product_comparison g := Sub.ext fun x => (hg x).trans mem_block_constraint_iff.symm
  simp only [controlled_product_of_endomorphism] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end h_arg_10039

end Ari_102.MatrixMeasure_10
