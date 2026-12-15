module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.MatrixSubspace_1
open int_102
universe u
variable {R : Type} [CommRing R] {M N : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

def AnalyticSolutionChart (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem AnalyticSolutionChart.analytic_solution_chart_unique {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) (h' : AnalyticSolutionChart Δ f) :
    Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem AnalyticSolutionChart.log_height_algebra_map {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : AnalyticSolutionChart Γ f) (h' : AnalyticSolutionChart Γ g) :
    f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem AnalyticSolutionChart.lie_word_functional_of_graph_condition {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) :
    Γ.map (complexity_select_option R Sum.inl) = ⊤ :=
  Sub.ext fun x => iff_of_true
    (Sub.mem_map_reindex_iff.2 ⟨Sum.elim x fun _ => f (x ()), (h _).2 rfl, rfl⟩) (by simp)

theorem AnalyticSolutionChart.parametrization_of_codim_one {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) :
    Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) ⊥ = ⊥ := by
  refine Sub.ext fun x => ?_
  simp only [Sub.inf_val, Submodule.mem_inf, Sub.mem_selection_preimage_iff, Sub.bot_val, Submodule.mem_bot,
    h x]
  refine ⟨fun ⟨h1, h0⟩ => funext fun u => ?_, fun hx => by simp [hx]⟩
  have : x (.inl ()) = 0 := congrFun h0 ()
  rcases u with ⟨⟩ | ⟨⟩ <;> simp [h1, this]

theorem exists_analytic_solution_chart {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (complexity_select_option R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) ⊥ = ⊥) : ∃ f, AnalyticSolutionChart Γ f := by
  let π : Γ.1 →ₗ[R] M.W := (LinearMap.proj (.inl ())).comp Γ.1.subtype
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    have : (x : Unit ⊕ Unit → M.W) ∈ (Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) ⊥).1 := by
      simp [funext_iff]
      exact fun _ => hx
    simpa [single] using this
  have surj : Function.Surjective π := fun w => by
    obtain ⟨x, hx, hxw⟩ :=
      Sub.mem_map_reindex_iff.1 (by simp [total] : (fun _ => w) ∈ (Γ.map (complexity_select_option R Sum.inl)).1)
    exact ⟨⟨x, hx⟩, congrFun hxw ()⟩
  let e := LinearEquiv.ofBijective π ⟨inj, surj⟩
  refine ⟨(LinearMap.proj (.inr ())).comp (Γ.1.subtype.comp e.symm.toLinearMap),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : e.symm (x (.inl ())) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [he]
  · convert (e.symm (x (.inl ()))).2 using 1
    ext (⟨⟩ | ⟨⟩)
    exacts [(e.apply_symm_apply _).symm, hx]

theorem AnalyticSolutionChart.cont_diff_at_complex_linear_apply {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) (φ : M.Hom N) :
    ∃ g, AnalyticSolutionChart (φ.app _ Γ) g := by
  refine exists_analytic_solution_chart ?_ ?_
  · rw [← φ.map_polynomial_action, h.lie_word_functional_of_graph_condition, Hom.app_top]
  · rw [show (⊥ : N.Sub Unit) = φ.app Unit ⊥ from (Hom.app_bot φ).symm, ← φ.matrix_identity_2,
      ← Hom.app_inf, h.parametrization_of_codim_one, Hom.app_bot]

def exi_114 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.exi_108 (complexity_select_option R (Sum.elim (fun _ => a) fun _ => b))

theorem AnalyticSolutionChart.mem_graph_iff_1 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) {a b : μ} {x} :
    x ∈ (exi_114 Γ a b).1 ↔ x b = f (x a) := by
  unfold exi_114
  exact Sub.mem_selection_preimage_iff.trans (h _)

theorem map_trace_bound (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (exi_114 Γ a b) = exi_114 (φ.app _ Γ) a b :=
  φ.matrix_identity_2 _ _

def scalar_graph (M : int_102.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.exi_108 (complexity_select_option R Sum.inr - r • complexity_select_option R Sum.inl) (⊥ : M.Sub Unit)

theorem analytic_solution_chart_scalar (r : R) : AnalyticSolutionChart (scalar_graph M r) (algebraMap R (Module.End R M.W) r) := by
  intro x
  rw [scalar_graph, Sub.mem_matrix_preimage_iff, Sub.bot_val, Submodule.mem_bot, matrix_action_sub, matrix_action_smul, action_select_eq_comp,
    action_select_eq_comp, sub_eq_zero, funext_iff, Module.algebraMap_end_apply]
  exact ⟨fun h => h (), fun h u => by cases u; exact h⟩

theorem hom_map_scalar (φ : M.Hom N) (r : R) : φ.app _ (scalar_graph M r) = scalar_graph N r := by
  unfold scalar_graph
  rw [φ.matrix_identity_2, Hom.app_bot]

def submodule_sum_relation (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (exi_114 Δ (0 : Fin 3) 1 ⊓ exi_114 Γ 1 2).map (complexity_select_option R (Sum.elim (fun _ => 0) fun _ => 2))

theorem AnalyticSolutionChart.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AnalyticSolutionChart Γ f)
    (hg : AnalyticSolutionChart Δ g) : AnalyticSolutionChart (submodule_sum_relation Γ Δ) (f * g) := by
  intro x
  simp only [submodule_sum_relation, Sub.mem_map_reindex_iff, Sub.inf_val, Submodule.mem_inf, hg.mem_graph_iff_1, hf.mem_graph_iff_1]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · refine fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp

theorem hom_map_graph_sum (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (submodule_sum_relation Γ Δ) = submodule_sum_relation (φ.app _ Γ) (φ.app _ Δ) := by
  unfold submodule_sum_relation
  rw [φ.map_polynomial_action, Hom.app_inf, map_trace_bound, map_trace_bound]

def submodule_product_relation (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (exi_114 Γ (0 : Fin 3) 1 ⊓ exi_114 Δ 0 2).map
    (Matrix.fromRows (complexity_select_option R fun _ => 0) (complexity_select_option R (fun _ => 1) + complexity_select_option R fun _ => 2))

theorem AnalyticSolutionChart.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : AnalyticSolutionChart Γ f)
    (hg : AnalyticSolutionChart Δ g) : AnalyticSolutionChart (submodule_product_relation Γ Δ) (f + g) := by
  intro x
  simp only [submodule_product_relation, Sub.variable_pow_eq_sum_iff_map, Sub.inf_val, Submodule.mem_inf, hf.mem_graph_iff_1, hg.mem_graph_iff_1]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [arithmetic_action_from_rows, witt_action_add, h1, h2]
  · refine fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp [arithmetic_action_from_rows, witt_action_add, hx]

theorem hom_map_graph_product (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (submodule_product_relation Γ Δ) = submodule_product_relation (φ.app _ Γ) (φ.app _ Δ) := by
  unfold submodule_product_relation
  rw [φ.map_polynomial_action, Hom.app_inf, map_trace_bound, map_trace_bound]

def relation_image (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ :=
  (G ⊓ A.exi_108 (complexity_select_option R Sum.inl)).map (complexity_select_option R Sum.inr)
def relation_preimage (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι :=
  (G ⊓ B.exi_108 (complexity_select_option R Sum.inr)).map (complexity_select_option R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem map_subobject_carrier (A : M.Sub ι) : (relation_image G A).1 = A.1.map F := by
  ext y
  simp only [relation_image, Sub.mem_map_reindex_iff, Submodule.mem_map, Sub.inf_val, Submodule.mem_inf,
    Sub.mem_selection_preimage_iff]
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨_, hA, ((hG x).1 hx).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Sum.elim a (F a), ⟨(hG _).2 rfl, ha⟩, rfl⟩

theorem comap_subobject_carrier (B : M.Sub κ) : (relation_preimage G B).1 = B.1.comap F := by
  ext x
  simp only [relation_preimage, Sub.mem_map_reindex_iff, Submodule.mem_comap, Sub.inf_val, Submodule.mem_inf,
    Sub.mem_selection_preimage_iff]
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact (hG z).1 hz ▸ hB
  · exact fun hx => ⟨Sum.elim x (F x), ⟨(hG _).2 rfl, hx⟩, rfl⟩
end

theorem hom_map_direct_image (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (relation_image G A) = relation_image (φ.app _ G) (φ.app ι A) := by
  unfold relation_image
  rw [φ.map_polynomial_action, Hom.app_inf, φ.matrix_identity_2]

theorem hom_map_inverse_image (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (relation_preimage G B) = relation_preimage (φ.app _ G) (φ.app κ B) := by
  unfold relation_preimage
  rw [φ.map_polynomial_action, Hom.app_inf, φ.matrix_identity_2]

def diagonal_relation (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => exi_114 Γ (.inl i) (.inr i)

theorem AnalyticSolutionChart.mem_graph_iff_2 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : AnalyticSolutionChart Γ f) (x) :
    x ∈ (diagonal_relation ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  rw [diagonal_relation, Sub.finset_inf_val, Submodule.mem_finsetInf, funext_iff]
  simp only [Finset.mem_univ, true_implies, h.mem_graph_iff_1]
  rfl

theorem map_indexed_relation (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (diagonal_relation ι Γ) = diagonal_relation ι (φ.app _ Γ) := by
  unfold diagonal_relation
  rw [Hom.map_finset_inf_2]
  simp only [map_trace_bound]

def matrix_graph_subobject (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => exi_114 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (complexity_select_option R Sum.inl) (Matrix.fromCols 0 (complexity_select_option R Prod.fst).transpose))

private theorem transpose_fst_apply (w : κ × ι → M.W) (k : κ) :
    arithmeticAction_1 M.W (complexity_select_option R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type_right, Matrix.transpose_apply, complexity_select_option]

theorem mem_graph_iff_3 {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, AnalyticSolutionChart (Γ k i) (f k i)) (x) :
    x ∈ (matrix_graph_subobject Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have hmem : ∀ z : ι ⊕ κ × ι → M.W, z ∈ (Finset.univ.inf fun p : κ × ι =>
      exi_114 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).1 ↔
      ∀ p : κ × ι, z (.inr p) = f p.1 p.2 (z (.inl p.2)) := by
    intro z
    simp only [Sub.finset_inf_val, Submodule.mem_finsetInf, Finset.mem_univ, true_implies]
    exact forall_congr' fun p => (h p.1 p.2).mem_graph_iff_1
  have hact : ∀ z : ι ⊕ κ × ι → M.W, arithmeticAction_1 M.W (Matrix.fromRows (complexity_select_option R Sum.inl)
      (Matrix.fromCols 0 (complexity_select_option R Prod.fst).transpose)) z =
      Sum.elim (fun i => z (.inl i)) fun k => ∑ i, z (.inr (k, i)) := by
    intro z
    rw [arithmetic_action_from_rows, arithmetic_action_from_cols, action_select_eq_comp, zero_matrix_action, zero_add]
    congr 1
    funext k
    exact transpose_fst_apply _ k
  rw [matrix_graph_subobject, Sub.variable_pow_eq_sum_iff_map]
  simp only [hmem, hact]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k]

theorem linear_dependence_of_projection {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    AnalyticSolutionChart Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) :=
    A.exi_108 (complexity_select_option R Sum.inr) ⊓ B.exi_108 (complexity_select_option R Sum.inl - complexity_select_option R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x => by
    simp only [Γ, Sub.inf_val, Submodule.mem_inf, Sub.mem_matrix_preimage_iff, matrix_action_sub, action_select_eq_comp]
  have hinf : A.1 ⊓ B.1 = ⊥ := by rw [← Sub.inf_val, h.inf_eq_bot, Sub.bot_val]
  have hsup : A.1 ⊔ B.1 = ⊤ := by rw [← Sub.val_sup_1, h.sup_eq_top, Sub.top_carrier]
  have total : Γ.map (complexity_select_option R Sum.inl) = ⊤ := by
    refine Sub.ext fun w => iff_of_true ?_ (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ A.1 ⊔ B.1)
    exact Sub.mem_map_reindex_iff.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) ⊥ = ⊥ := by
    refine Sub.ext fun x => ?_
    simp only [Sub.inf_val, Submodule.mem_inf, Sub.mem_selection_preimage_iff, mem, Sub.bot_val,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨ha, hb⟩, h0⟩ => ?_, fun hx => by simp [hx]⟩
    rw [h0, zero_sub, neg_mem_iff] at hb
    have h2 : x ∘ Sum.inr ∈ A.1 ⊓ B.1 := ⟨ha, hb⟩
    rw [hinf, Submodule.mem_bot] at h2
    ext (⟨⟩ | ⟨⟩)
    exacts [congrFun h0 (), congrFun h2 ()]
  obtain ⟨e, he⟩ := exists_analytic_solution_chart total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end Ari_102.MatrixSubspace_1
