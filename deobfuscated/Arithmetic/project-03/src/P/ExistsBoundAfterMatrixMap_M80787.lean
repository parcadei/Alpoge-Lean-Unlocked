module

public import P.ExistsBoundAfterMatrixMap_M52415

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
set_option linter.unusedSectionVars false

namespace int_102
variable {R : Type} [CommRing R] {M N P : int_102.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem le_iff_pointwise {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem inf_val (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem val_sup_1 (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem top_carrier : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem bot_val : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem coe_map_eq_map_arithmetic_action (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (arithmeticAction_1 M.W t) := rfl
@[simp] theorem transformed_submodule_carrier_eq_comap (t : Matrix κ ι R) (B : M.Sub κ) : (B.exi_108 t).1 = B.1.comap (arithmeticAction_1 M.W t) := rfl
theorem variable_pow_eq_sum_iff_map {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, arithmeticAction_1 M.W t x = y := Iff.rfl
theorem mem_matrix_preimage_iff {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.exi_108 t).1 ↔ arithmeticAction_1 M.W t x ∈ B.1 := Iff.rfl
theorem mem_sum_index_submodule_iff {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.sum_index_submodule B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_weighted_product_iff {A : J → M.Sub ι} {x} : x ∈ (Sub.wei_100 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem aeval_mem_submodule_pow {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_scalar_family_iff {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.homogeneous_gradient_estimate v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [binary_map_apply_eq_sum]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [binary_map_apply_eq_sum]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem finset_sup_val (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem finset_inf_val (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem map_comap_galois_connection (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.exi_108 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem map_le_iff_le_comap_2 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.exi_108 t :=
  map_comap_galois_connection t A B
theorem map_monomial_1 (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (map_comap_galois_connection t).monotone_l h
theorem monotone_setoid_comap (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.exi_108 t ≤ B.exi_108 t :=
  (map_comap_galois_connection t).monotone_u h
theorem subspace_correspondence_map_sup (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (map_comap_galois_connection t).l_sup
theorem comap_inf_1 (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).exi_108 t = A.exi_108 t ⊓ B.exi_108 t :=
  (map_comap_galois_connection t).u_inf
@[simp] theorem map_bot_1 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (map_comap_galois_connection t).l_bot
@[simp] theorem matrix_comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).exi_108 t = ⊤ := (map_comap_galois_connection t).u_top
theorem ring_map_comp_compatible (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [arithmetic_action_mul_1, Submodule.map_comp]
theorem matrix_pullback_comp (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.exi_108 s).exi_108 t = C.exi_108 (s * t) :=
  Subtype.ext <| by simp [arithmetic_action_mul_1, Submodule.comap_comp]
@[simp] theorem map_one_1 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem comap_valuation_eq_one_iff_3 [DecidableEq ι] (A : M.Sub ι) : A.exi_108 (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem map_zero_matrix (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem matrix_preimage_zero (B : M.Sub κ) : B.exi_108 (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem map_inf_comap (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.exi_108 t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem map_inf_preimage_eq (t : Matrix κ ι R) (B : M.Sub κ) : (B.exi_108 t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← map_inf_comap, top_inf_eq]
theorem inf_comap_map_eq_sup (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).exi_108 t = A ⊔ (⊥ : M.Sub κ).exi_108 t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem map_eq_comap_of_inverse_2 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.exi_108 s := by
  refine le_antisymm (map_le_iff_le_comap_2.2 ?_) ?_
  · rw [matrix_pullback_comp, h', comap_valuation_eq_one_iff_3]
  · intro y hy
    exact ⟨_, hy, by rw [matrix_action_comp_1, h, one_matrix_action]⟩
theorem mem_selection_preimage_iff {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.exi_108 (complexity_select_option R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_matrix_preimage_iff, action_select_eq_comp]
theorem mem_map_reindex_iff {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (complexity_select_option R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [variable_pow_eq_sum_iff_map, action_select_eq_comp]
theorem sum_index_submodule_eq_inf (A : M.Sub ι) (B : M.Sub κ) : A.sum_index_submodule B = A.exi_108 (complexity_select_option R Sum.inl) ⊓ B.exi_108 (complexity_select_option R Sum.inr) :=
  Sub.ext fun _ => mem_sum_index_submodule_iff.trans (and_congr mem_selection_preimage_iff.symm mem_selection_preimage_iff.symm)
theorem coordinate_product_eq_inf (A : J → M.Sub ι) : Sub.wei_100 A = Finset.univ.inf fun j => (A j).exi_108 (complexity_select_option R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [mem_weighted_product_iff, finset_inf_val, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_selection_preimage_iff]
    rfl
theorem weighted_pow_eq_aeval (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.exi_108 (complexity_select_option R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [aeval_mem_submodule_pow, finset_inf_val, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_selection_preimage_iff]
    rfl
theorem sum_index_submodule_mono {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.sum_index_submodule B ≤ A'.sum_index_submodule B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem weighted_product_mono {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.wei_100 A ≤ Sub.wei_100 B :=
  fun _ hx => mem_weighted_product_iff.2 fun j => h j (mem_weighted_product_iff.1 hx j)
theorem span_insert_one_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => aeval_mem_submodule_pow.2 fun j => h (aeval_mem_submodule_pow.1 hx j)
theorem gradient_estimate_mono (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.homogeneous_gradient_estimate v ≤ V.homogeneous_gradient_estimate v := map_monomial_1 _ h
@[simp] theorem sum_index_top_top : (⊤ : M.Sub ι).sum_index_submodule (⊤ : M.Sub κ) = ⊤ := by simp [sum_index_submodule_eq_inf]
@[simp] theorem weighted_product_top : Sub.wei_100 (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => mem_weighted_product_iff.2 fun _ => trivial
@[simp] theorem mul_pow_factorization : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => aeval_mem_submodule_pow.2 fun _ => trivial
@[simp] theorem sum_index_submodule_bot : (⊥ : M.Sub ι).sum_index_submodule (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem weighted_product_bot : Sub.wei_100 (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from mem_weighted_product_iff.1 hx p.2) p.1
@[simp] theorem bot_pow_1 : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from aeval_mem_submodule_pow.1 hx i) ()
theorem sum_index_submodule_inf (A A' : M.Sub ι) (B B' : M.Sub κ) : A.sum_index_submodule B ⊓ A'.sum_index_submodule B' = (A ⊓ A').sum_index_submodule (B ⊓ B') := by
  simp only [sum_index_submodule_eq_inf, comap_inf_1]; ac_rfl
theorem weighted_product_inf (A B : J → M.Sub ι) : (Sub.wei_100 fun j => A j ⊓ B j) = Sub.wei_100 A ⊓ Sub.wei_100 B :=
  Sub.ext fun x => by simp only [inf_val, Submodule.mem_inf, mem_weighted_product_iff, forall_and]
theorem inf_pow (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [inf_val, Submodule.mem_inf, aeval_mem_submodule_pow, forall_and]
theorem weighted_product_sup (A B : J → M.Sub ι) : (Sub.wei_100 fun j => A j ⊔ B j) = Sub.wei_100 A ⊔ Sub.wei_100 B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (weighted_product_mono fun _ => le_sup_left) (weighted_product_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_weighted_product_iff.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, mem_weighted_product_iff.2 ha, fun p => b p.2 p.1, mem_weighted_product_iff.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem sup_pow_eq_sup (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (span_insert_one_pow_mono le_sup_left) (span_insert_one_pow_mono le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (aeval_mem_submodule_pow.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), aeval_mem_submodule_pow.2 ha, fun i => b i (), aeval_mem_submodule_pow.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem sum_index_submodule_sup (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').sum_index_submodule (B ⊔ B') = A.sum_index_submodule B ⊔ A'.sum_index_submodule B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (sum_index_submodule_mono le_sup_left le_sup_left) (sum_index_submodule_mono le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem gradient_map_eq_gradient_mul_vec (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.homogeneous_gradient_estimate v).map t = U.homogeneous_gradient_estimate (t.mulVec v) := by
  rw [homogeneous_gradient_estimate, ring_map_comp_compatible]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def analytic_at_matrix_of (M : int_102.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  map_polynomial_action t A := by simp only [BoundedLatticeHom.comp_apply, φ.map_polynomial_action, ψ.map_polynomial_action]
  matrix_identity_2 t A := by simp only [BoundedLatticeHom.comp_apply, φ.matrix_identity_2, ψ.matrix_identity_2]
@[simp] theorem identity_hom_apply (A : M.Sub ι) : (Hom.analytic_at_matrix_of M).app ι A = A := rfl
@[simp] theorem hom_comp_app (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem app_inf (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem app_sup (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem app_top : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem app_bot : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem map_finset_sup_2 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem map_finset_inf_2 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem map_sum_index_submodule (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.sum_index_submodule B) = (φ.app ι A).sum_index_submodule (φ.app κ B) := by
  simp only [Sub.sum_index_submodule_eq_inf, app_inf, φ.matrix_identity_2]
theorem app_weighted_product (A : J → M.Sub ι) : φ.app _ (Sub.wei_100 A) = Sub.wei_100 fun j => φ.app ι (A j) := by
  simp only [Sub.coordinate_product_eq_inf, map_finset_inf, Function.comp_def, φ.matrix_identity_2]
theorem map_submodule_pow (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.weighted_pow_eq_aeval, map_finset_inf, Function.comp_def, φ.matrix_identity_2]
theorem map_gradient (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.homogeneous_gradient_estimate v) = (φ.app Unit U).homogeneous_gradient_estimate v := φ.map_polynomial_action _ U
theorem exists_eventual_affine_exponent {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, GeneratedSublattice 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : GeneratedSublattice 𝒰 ι A) : GeneratedSublattice 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot]; exact .bot _
  | inf _ _ a b => rw [app_inf]; exact a.inf b
  | sup _ _ a b => rw [app_sup]; exact a.sup b
  | map t _ a => rw [φ.map_polynomial_action]; exact a.map t
  | comap t _ a => rw [φ.matrix_identity_2]; exact a.comap t
theorem maps_agree_on_generated_sublattice {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : GeneratedSublattice 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot, app_bot]
  | inf _ _ a b => rw [app_inf, app_inf, a, b]
  | sup _ _ a b => rw [app_sup, app_sup, a, b]
  | map t _ a => rw [φ.map_polynomial_action, ψ.map_polynomial_action, a]
  | comap t _ a => rw [φ.matrix_identity_2, ψ.matrix_identity_2, a]
end Hom

namespace GeneratedSublattice
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : GeneratedSublattice 𝒰 ι ⊤ := by
  simpa using (GeneratedSublattice.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem integral_hypotheses_finite_union (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, GeneratedSublattice 𝒰 ι (A j)) : GeneratedSublattice 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem ideal_condition_finset_inf (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, GeneratedSublattice 𝒰 ι (A j)) : GeneratedSublattice 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem sum_index_submodule {A : M.Sub ι} {B : M.Sub κ} (a : GeneratedSublattice 𝒰 ι A) (b : GeneratedSublattice 𝒰 κ B) : GeneratedSublattice 𝒰 _ (A.sum_index_submodule B) := by
  rw [Sub.sum_index_submodule_eq_inf]; exact (a.comap _).inf (b.comap _)
theorem wei_100 {A : J → M.Sub ι} (h : ∀ j, GeneratedSublattice 𝒰 ι (A j)) : GeneratedSublattice 𝒰 _ (Sub.wei_100 A) := by
  rw [Sub.coordinate_product_eq_inf]; exact ideal_condition_finset_inf _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, GeneratedSublattice 𝒱 Unit U) {A : M.Sub ι} (hA : GeneratedSublattice 𝒰 ι A) : GeneratedSublattice 𝒱 ι A :=
  (Hom.analytic_at_matrix_of M).exists_eventual_affine_exponent h hA
end GeneratedSublattice

namespace AdmissibleSubobjectAction
variable {G : Type} [Group G] (a : AdmissibleSubobjectAction G M)
@[simp] theorem inv_mul_vec_mul_vec_and_converse (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem action_inv_cancel (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def galois_submodule_order_iso (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.inv_mul_vec_mul_vec_and_converse g
  right_inv := a.action_inv_cancel g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem action_eq_hom_app (g : G) (A : M.Sub ι) : a.galois_submodule_order_iso g ι A = (a.hom g).app ι A := rfl
def exi_108 {H : Type} [Group H] (f : H →* G) : AdmissibleSubobjectAction H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end AdmissibleSubobjectAction
end int_102

end Ari_102
