import Std

/-!
# Exact majority C-colourings of odd toroidal grids

Standalone file, Lean 4.36.0. Run: lean OddTori.lean
No Mathlib, project, external data or generated proof objects are required.

On Fin m × Fin n the relation GridMax.near is orthogonal adjacency modulo
each coordinate. GridMax.Majority says every vertex has two distinct
neighbours of its own colour. GridMax.AllUsed requires surjectivity.

Main results:
* GridMax.exact_odd_tori: sharp maximum, 5 ≤ m ≤ n, m and n odd.
* GridMax.exact_local: sharp maximum when every class omits a row and column.
* GridMax.exact_bit_capacity: sharp bit count for stable group-repetition codes.
* GridMax.improvement: the shorter length threshold is 27.
* Torus27.counterexample: kernel computation of an explicit 171-colouring.
* Torus27.exact_171: the explicit lower bound and a matching upper bound.

The convention on the axes is rows first. Division of naturals means floor.
The additional enumeration of optimal square partitions is not formalized here.
Problem: arXiv:2608.27669v1, Conjecture 4 (torus); arXiv:2609.31674v1, §§6–7.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

/- 01. Finite sums, row and column counts, and parity. -/

/-! Finite sums and parity profiles. Uses only Lean 4's standard library. -/
namespace GridMax
noncomputable section
open Classical

variable {m n k : Nat}
abbrev Pt (m n : Nat) := Fin m × Fin n
abbrev Zone (m n : Nat) := Pt m n → Prop
def bit (p : Prop) : Nat := if p then 1 else 0
def tot (f : Fin n → Nat) := ((List.finRange n).map f).sum

theorem total_congr {f g : Fin n → Nat} (h : ∀ i, f i = g i) : tot f = tot g :=
  congrArg tot (funext h)

theorem tot_le {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : tot f ≤ tot g := by
  unfold tot
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih

theorem tot_add (f g : Fin n → Nat) :
    tot (fun i => f i + g i) = tot f + tot g := by
  unfold tot
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem tot_mul (a : Nat) (f : Fin n → Nat) :
    tot (fun i => a * f i) = a * tot f := by
  unfold tot
  induction List.finRange n with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

@[simp] theorem tot_const (n a : Nat) : tot (fun _ : Fin n => a) = n*a := by
  have H (l : List (Fin n)) : (l.map (fun _ => a)).sum = l.length * a := by
    induction l with
    | nil => simp
    | cons b l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  unfold tot
  rw [H, List.length_finRange]

theorem swap_tot (f : Fin m → Fin n → Nat) :
    tot (fun i => tot (f i)) = tot (fun j => tot (fun i => f i j)) := by
  unfold tot
  induction List.finRange m with
  | nil => exact (show (0:Nat) = tot (fun _ : Fin n => 0) by simp)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (tot_add (f a) (fun j => (l.map (fun i => f i j)).sum)).symm

theorem tot_at (f : Fin n → Nat) (i : Fin n) : f i ≤ tot f := by
  have H (l : List (Fin n)) (hi : i ∈ l) : f i ≤ (l.map f).sum := by
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hi with e|e
      · subst a; omega
      · have := ih e; omega
  exact H _ (List.mem_finRange i)

@[simp] theorem tot_one (a : Fin n) : tot (fun i => bit (i = a)) = 1 := by
  have H (l : List (Fin n)) (hh : l.Nodup) :
      (l.map (fun i => bit (i = a))).sum = bit (a ∈ l) := by
    induction l with
    | nil => simp [bit]
    | cons b l ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hh
      simp only [List.map_cons, List.sum_cons, ih hd]
      by_cases e : a = b
      · subst b; simp [bit,hn]
      · simp [bit,e, Ne.symm e]
  unfold tot
  rw [H _ (List.nodup_finRange n)]
  simp [bit]

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit; split <;> split <;> simp_all

theorem bit_or (p q : Prop) : bit (p ∨ q) ≤ bit p + bit q := by
  unfold bit; split <;> split <;> split <;> simp_all

theorem bit_pos {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
theorem bit_neg {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]

theorem pair_sum_le (f : Fin n → Nat) (a b : Fin n) (hne : a ≠ b)
    (c : Nat) (ha : c ≤ f a) (hb : c ≤ f b) : c + c ≤ tot f := by
  have z : tot (fun i => c * bit (i=a) + c * bit (i=b)) ≤ tot f := by
    apply tot_le
    intro i
    by_cases pa : i=a
    · subst i; simpa [bit,hne] using ha
    by_cases pb : i=b
    · subst i; simpa [bit,pa] using hb
    simp [bit,pa,pb]
  rw [tot_add, tot_mul, tot_mul, tot_one, tot_one] at z
  simpa using z

theorem parity_tot (f : Fin n → Nat) : tot f = 2 * tot (fun i => f i / 2) +
    tot (fun i => f i % 2) := by
  rw [← tot_mul, ← tot_add]
  exact total_congr fun i => (Nat.div_add_mod (f i) 2).symm

def tr (s : Zone m n) : Zone n m := fun p => s p.swap
def row (s : Zone m n) (i : Fin m) := tot (fun j => bit (s (i,j)))
def size (s : Zone m n) := tot (row s)
def lines (s : Zone m n) := tot (fun i => bit (∃ j, s (i,j)))
def odds (s : Zone m n) := tot (fun i => row s i % 2)
def One (p : Pt m n) : Zone m n := fun u => u = p
def NonemptyZ (s : Zone m n) := ∃ p, s p
def Full (s : Zone m n) := ∀ i, ∃ j, s (i,j)
def Narrow (s : Zone m n) := lines s + lines (tr s) ≤ size s + 1
def Sub (s t : Zone m n) := ∀ p, s p → t p
def Parts (s a b : Zone m n) := ∀ p, bit (s p) = bit (a p) + bit (b p)
def Insert (s : Zone m n) (p : Pt m n) : Zone m n := fun u => s u ∨ u = p
def Erase (s : Zone m n) (p : Pt m n) : Zone m n := fun u => s u ∧ u ≠ p

@[simp] theorem tr_tr (s : Zone m n) : tr (tr s) = s := rfl
@[simp] theorem size_tr (s : Zone m n) : size (tr s) = size s :=
  (swap_tot fun i j => bit (s (i,j))).symm

theorem row_mono {s t : Zone m n} (h : Sub s t) (i : Fin m) : row s i ≤ row t i :=
  tot_le fun j => bit_mono (h (i,j))

theorem size_mono {s t : Zone m n} (h : Sub s t) : size s ≤ size t := tot_le (row_mono h)

theorem size_pos {s : Zone m n} (h : NonemptyZ s) : 1 ≤ size s := by
  obtain ⟨⟨i,j⟩,hp⟩ := h
  have w : bit (s (i,j)) ≤ row s i := tot_at (fun l => bit (s (i,l))) j
  rw [bit_pos hp] at w
  exact Nat.le_trans w (tot_at (row s) i)

theorem row_empty {s : Zone m n} {i : Fin m} (h : ¬ ∃ j, s (i,j)) : row s i = 0 := by
  unfold row
  have : (fun j => bit (s (i,j))) = fun _ => 0 :=
    funext fun j => bit_neg (fun hj => h ⟨j,hj⟩)
  simp [this]

theorem row_pos {s : Zone m n} {i : Fin m} (h : ∃ j, s (i,j)) : 1 ≤ row s i := by
  obtain ⟨j,hj⟩ := h
  have w : bit (s (i,j)) ≤ row s i := tot_at (fun l => bit (s (i,l))) j
  rwa [bit_pos hj] at w

theorem row_bound (s : Zone m n) (i : Fin m) : row s i ≤ lines (tr s) := by
  apply tot_le
  exact fun _ => bit_mono fun h => ⟨i,h⟩

theorem odds_lines (s : Zone m n) : odds s ≤ lines s := by
  apply tot_le
  intro i
  by_cases h : ∃ j, s (i,j)
  · rw [bit_pos h]; omega
  · rw [row_empty h]; exact Nat.zero_le _

theorem odds_size (s : Zone m n) : odds s ≤ size s :=
  tot_le (fun i => Nat.mod_le (row s i) 2)

theorem full_lines {s : Zone m n} (hf : Full s) : lines s = m := by
  unfold lines
  have z : (fun i => bit (∃ j, s (i,j))) = fun _ => 1 :=
    funext fun i => bit_pos (hf i)
  simp [z]

theorem full_mono {s t : Zone m n} (h : Sub s t) (hf : Full s) : Full t := by
  intro i
  obtain ⟨j,hj⟩ := hf i
  exact ⟨j,h _ hj⟩

theorem Parts.flip {s a b : Zone m n} (h : Parts s a b) :
    Parts (tr s) (tr a) (tr b) := fun p => h p.swap

theorem Parts.rows {s a b : Zone m n} (h : Parts s a b) (i : Fin m) :
    row s i = row a i + row b i := by
  unfold row; rw [← tot_add]; exact total_congr fun j => h (i,j)

theorem Parts.vol {s a b : Zone m n} (h : Parts s a b) :
    size s = size a + size b := by
  unfold size; rw [← tot_add]; exact total_congr h.rows

theorem Parts.odd {s a b : Zone m n} (h : Parts s a b) :
    odds s ≤ odds a + odds b := by
  unfold odds; rw [← tot_add]; apply tot_le
  intro i; rw [h.rows]; omega

theorem singleton_row (p : Pt m n) (i : Fin m) : row (One p) i = bit (i = p.1) := by
  rcases p with ⟨x,y⟩
  by_cases e : i=x
  · subst i; simp [row,One,bit_pos]
  · simp [row,One,e,bit]

theorem singleton_lines (p : Pt m n) : lines (One p) = 1 := by
  rcases p with ⟨x,y⟩
  simp [lines,One]

theorem singleton_size (p : Pt m n) : size (One p) = 1 := by
  unfold size
  rw [total_congr (singleton_row p)]
  exact tot_one _

theorem singleton_narrow (p : Pt m n) : Narrow (One p) := by
  have z : tr (One p) = One p.swap := by
    funext x; apply propext; simp [tr, One, Prod.ext_iff, and_comm]
  simp [Narrow, z, singleton_lines, singleton_size]

theorem insert_size {s : Zone m n} {p : Pt m n} (h : ¬ s p) :
    size (Insert s p) = size s + 1 := by
  have z : Parts (Insert s p) s (One p) := by
    intro u
    by_cases hu : u=p
    · subst u; simp [bit,Insert,One,h]
    · simp [bit,Insert,One,hu]
  rw [z.vol,singleton_size]

theorem erase_size {s : Zone m n} {p : Pt m n} (h : s p) :
    size s = size (Erase s p) + 1 := by
  have z : Parts s (Erase s p) (One p) := by
    intro u
    by_cases hu : u=p
    · subst u; simp [bit,Erase,One,h]
    · simp [bit,Erase,One,hu]
  rw [z.vol,singleton_size]

end
end GridMax

/- 02. Cycle geometry and cutting at an unused coordinate. -/

namespace GridMax
noncomputable section
open Classical

variable {m n : Nat}

def Step (i j : Fin n) : Prop :=
  i.val+1 = j.val ∨ j.val+1 = i.val ∨
  (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n)

def near (p q : Pt m n) : Prop :=
  (p.1=q.1 ∧ Step p.2 q.2) ∨ (p.2=q.2 ∧ Step p.1 q.1)

def Two (s : Zone m n) (p : Pt m n) :=
  ∃ x y, s x ∧ s y ∧ near p x ∧ near p y ∧ x ≠ y
def Good (s : Zone m n) := ∀ p, s p → Two s p

theorem Step.rev {i j : Fin n} (h : Step i j) : Step j i := by
  unfold Step at *; omega
theorem Step.ne {i j : Fin n} (hn : 2 ≤ n) (h : Step i j) : i ≠ j := by
  unfold Step at *; omega

theorem near.rev {p q : Pt m n} (h : near p q) : near q p := by
  rcases h with ⟨e,t⟩|⟨e,t⟩
  · exact Or.inl ⟨e.symm,t.rev⟩
  · exact Or.inr ⟨e.symm,t.rev⟩

theorem near.swap {p q : Pt m n} (h : near p q) : near p.swap q.swap := h.symm

theorem near.ne {p q : Pt m n} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : near p q) : p ≠ q := by
  intro e; subst q
  rcases h with ⟨_,t⟩|⟨_,t⟩
  · exact t.ne hn rfl
  · exact t.ne hm rfl

theorem Good.flip {s : Zone m n} (h : Good s) : Good (tr s) := by
  intro p hp
  obtain ⟨x,y,hx,hy,ax,ay,ne⟩ := h p.swap hp
  exact ⟨x.swap,y.swap,hx,hy,ax.swap,ay.swap, fun e => ne (congrArg Prod.swap e)⟩

theorem Two.restrict {a b : Zone m n} {p : Pt m n} (h : Two a p)
    (cut : ∀ u, a u → near p u → b u) : Two b p := by
  obtain ⟨x,y,hx,hy,ax,ay,e⟩ := h
  exact ⟨x,y,cut _ hx ax,cut _ hy ay,ax,ay,e⟩

def rank (z i : Fin n) : Nat :=
  if z.val ≤ i.val then i.val - z.val else i.val+n-z.val

theorem rank_inj {z i j : Fin n} (h : rank z i = rank z j) : i=j := by
  unfold rank at h; split at h <;> split at h <;> omega

theorem Step.rank_adj {z i j : Fin n} (h : Step i j) (hi : i≠z) (hj : j≠z) :
    rank z i + 1 = rank z j ∨ rank z j + 1 = rank z i := by
  unfold Step at h
  unfold rank
  split <;> split <;> omega

theorem tr_insert (s : Zone m n) (p : Pt m n) :
    tr (Insert s p) = Insert (tr s) p.swap := by
  funext x; apply propext; simp [tr,Insert,Prod.ext_iff,and_comm]

theorem insert_lines (s : Zone m n) (p : Pt m n) :
    lines (Insert s p) ≤ lines s + 1 := by
  have w : lines (Insert s p) ≤ tot (fun i => bit (∃ j, s (i,j)) + bit (i=p.1)) := by
    apply tot_le
    intro i
    apply Nat.le_trans _ (bit_or _ _)
    apply bit_mono
    rintro ⟨j,hj⟩
    rcases hj with hj|hj
    · exact Or.inl ⟨j,hj⟩
    · exact Or.inr (congrArg Prod.fst hj)
  rw [tot_add,tot_one] at w
  exact w

theorem insert_same_row {s : Zone m n} {u p : Pt m n} (hu : s u) (e : p.1=u.1) :
    lines (Insert s p) ≤ lines s := by
  apply tot_le
  intro i
  apply bit_mono
  rintro ⟨j,hj⟩
  rcases hj with hj|hj
  · exact ⟨j,hj⟩
  · have g : i=u.1 := (congrArg Prod.fst hj).trans e
    subst i; exact ⟨u.2,hu⟩

theorem Narrow.add {s : Zone m n} {p u : Pt m n}
    (h : Narrow s) (out : ¬s p) (hu : s u) (a : near p u) : Narrow (Insert s p) := by
  unfold Narrow at *
  rw [tr_insert,insert_size out]
  rcases a with ⟨e,_⟩|⟨e,_⟩
  · have w := insert_same_row hu e
    have t := insert_lines (tr s) p.swap
    omega
  · have w := insert_same_row (s:=tr s) (p:=p.swap) (u:=u.swap) hu e
    have t := insert_lines s p
    omega

/-- A row containing just one point forces a neighbour on each side of
    the row, in the order obtained by cutting at an empty row z. -/
theorem lonely {s : Zone m n} (hs : Good s) {z : Fin m} (hz : ∀ j, ¬s (z,j))
    {i : Fin m} (e : row s i = 1) (hn : 2 ≤ n) :
    ∃ v : Pt m n, s v ∧ v.1=i ∧ (∀ p, s p → p.1=i → p=v) ∧
      (∃ p, s p ∧ rank z p.1 < rank z i) ∧ (∃ p, s p ∧ rank z i < rank z p.1) := by
  have nz (p : Pt m n) (hp : s p) : p.1 ≠ z := by
    intro h; exact hz p.2 (h ▸ (show s (p.1,p.2) from hp))
  have h : ∃ j, s (i,j) := by
    apply Classical.byContradiction; intro no
    have := row_empty no; omega
  obtain ⟨j,hj⟩ := h
  have eq (p : Pt m n) (hp : s p) (ep : p.1=i) : p=(i,j) := by
    rcases p with ⟨i',k⟩
    change i'=i at ep; subst i'
    by_cases hkj : k=j
    · subst k; rfl
    have h2 : 1+1 ≤ row s i := pair_sum_le (fun l => bit (s (i,l))) k j hkj 1
      (by simp [bit,hp]) (by simp [bit,hj])
    omega
  have vert (x : Pt m n) (hx : s x) (ax : near (i,j) x) :
      x.2=j ∧ (rank z i + 1 = rank z x.1 ∨ rank z x.1 + 1 = rank z i) := by
    rcases ax with ⟨g,t⟩|⟨g,t⟩
    · have b := eq x hx g.symm
      exact False.elim ((t.ne hn) (congrArg Prod.snd b).symm)
    · exact ⟨g.symm,t.rank_adj (nz _ hj) (nz _ hx)⟩
  obtain ⟨x,y,hx,hy,ax,ay,ne⟩ := hs (i,j) hj
  obtain ⟨xx,ex⟩ := vert x hx ax
  obtain ⟨yy,ey⟩ := vert y hy ay
  have diff : rank z x.1 ≠ rank z y.1 := fun h =>
    ne (Prod.ext (rank_inj h) (xx.trans yy.symm))
  refine ⟨(i,j),hj,rfl,eq,?_⟩
  by_cases h : rank z x.1 < rank z i
  · exact ⟨⟨x,hx,h⟩,⟨y,hy,by omega⟩⟩
  · exact ⟨⟨y,hy,by omega⟩,⟨x,hx,by omega⟩⟩

theorem missed {s : Zone m n} (h : ¬Full s) :
    ∃ i, ∀ j, ¬s (i,j) := by
  unfold Full at h
  simpa only [Classical.not_forall,not_exists] using h

end
end GridMax

/- 03. Pruning the two sides of a singleton row. -/

namespace GridMax
noncomputable section
open Classical
variable {m n : Nat}

def Three (s a b p : Zone m n) :=
  ∀ x, bit (s x) = bit (a x) + bit (b x) + bit (p x)
def Apart (a b : Zone m n) := ∀ x y, a x → b y → ¬near x y
def Almost (a : Zone m n) :=
  (∀ x, a x → ∃ y, a y ∧ near x y) ∧
  (∀ x y, a x → a y → ¬Two a x → ¬Two a y → x=y)

theorem Three.perm {s a b p : Zone m n} (h : Three s a b p) :
    Three s b a p := by
  intro x; rw [h x, Nat.add_comm (bit (a x))]

theorem Three.flip {s a b p : Zone m n} (h : Three s a b p) :
    Three (tr s) (tr a) (tr b) (tr p) := fun x => h x.swap

theorem Three.sub {s a b p : Zone m n} (h : Three s a b p) : Sub a s := by
  intro x ha
  apply Classical.byContradiction; intro no
  have e := h x
  rw [bit_neg no,bit_pos ha] at e; omega

theorem Three.vol {s a b p : Zone m n} (h : Three s a b p) :
    size s = size a + size b + size p := by
  unfold size; rw [← tot_add, ← tot_add]
  apply total_congr
  intro i
  unfold row; rw [← tot_add, ← tot_add]
  exact total_congr fun j => h (i,j)

theorem Three.odd {s a b p : Zone m n} (h : Three s a b p) :
    odds s ≤ odds a + odds b + odds p := by
  unfold odds; rw [← tot_add, ← tot_add]
  apply tot_le
  intro i
  have e : row s i = row a i + row b i + row p i := by
    unfold row; rw [← tot_add, ← tot_add]
    exact total_congr fun j => h (i,j)
  rw [e]; omega

theorem Three.move {s a b p : Zone m n} {x : Pt m n}
    (h : Three s a b p) (ha : a x) (hp : ¬p x) :
    Three s (Erase a x) b (Insert p x) := by
  intro y
  rw [h y]
  by_cases e : y=x
  · subst y; simp [bit, Erase, Insert,ha,hp,Nat.add_comm]
  · simp [Erase,Insert,e]

theorem Apart.rev {a b : Zone m n} (h : Apart a b) :
    Apart b a := fun x y hx hy e => h y x hy hx e.rev

theorem Almost.del {a : Zone m n} {x : Pt m n} (hm : 2≤m) (hn : 2≤n)
    (h : Almost a) (hx : a x) (weak : ¬Two a x) :
    NonemptyZ (Erase a x) ∧ Almost (Erase a x) := by
  obtain ⟨y,hy,e⟩ := h.1 x hx
  have ex (u : Pt m n) (hu : Erase a x u) : Two a u :=
    Classical.byContradiction (fun no => hu.2 (h.2 u x hu.1 hx no weak))
  have bad (u : Pt m n) (hu : Erase a x u) (d : ¬Two (Erase a x) u) : near x u := by
    apply Classical.byContradiction; intro na
    apply d
    exact (ex u hu).restrict (fun v hv av => ⟨hv,fun g => na (g ▸ av.rev)⟩)
  refine ⟨⟨y,hy,e.rev.ne hm hn⟩,?_,?_⟩
  · intro u hu
    obtain ⟨v,w,hv,hw,av,aw,vw⟩ := ex u hu
    by_cases h : v=x
    · subst v; exact ⟨w,⟨hw,Ne.symm vw⟩,aw⟩
    · exact ⟨v,⟨hv,h⟩,av⟩
  · intro u v hu hv nu nv
    apply Classical.byContradiction; intro ne
    exact weak ⟨u,v,hu.1,hv.1,bad u hu nu,bad v hv nv,ne⟩

theorem peel {s a b p : Zone m n} (hm : 2≤m) (hn : 2≤n)
    (hs : Good s) (h : Three s a b p) (ha : NonemptyZ a) (hw : Almost a)
    (hab : Apart a b) (hp : Narrow p) :
    ∃ u q, Three s u b q ∧ NonemptyZ u ∧ Good u ∧ Apart u b ∧ Narrow q := by
  suffices ∀ d : Nat, ∀ a p : Zone m n, size a = d → Three s a b p → NonemptyZ a →
      Almost a → Apart a b → Narrow p →
      ∃ u q, Three s u b q ∧ NonemptyZ u ∧ Good u ∧ Apart u b ∧ Narrow q from
    this _ a p rfl h ha hw hab hp
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a p hd h ha hw hab hp
    by_cases hg : Good a
    · exact ⟨a,p,h,ha,hg,hab,hp⟩
    have ex : ∃ x, a x ∧ ¬Two a x := by
      apply Classical.byContradiction; intro ne
      exact hg (fun x hx => Classical.byContradiction (fun no => ne ⟨x,hx,no⟩))
    obtain ⟨x,hx,weak⟩ := ex
    have npx : ¬p x := by
      intro he
      have g := h x
      rw [bit_pos (h.sub x hx),bit_pos hx,bit_pos he] at g
      omega
    have hook : ∃ y, p y ∧ near x y := by
      apply Classical.byContradiction; intro no
      apply weak
      apply (hs x (h.sub x hx)).restrict
      intro y hy ay
      have nby := fun by' => hab x y hx by' ay
      have npy : ¬p y := fun py => no ⟨y,py,ay⟩
      apply Classical.byContradiction; intro nay
      have g := h y
      rw [bit_pos hy,bit_neg nay,bit_neg nby,bit_neg npy] at g
      omega
    obtain ⟨y,py,ay⟩ := hook
    obtain ⟨hne,hweak⟩ := hw.del hm hn hx weak
    have sm : size (Erase a x) < d := by have := erase_size hx; omega
    exact ih _ sm (Erase a x) (Insert p x) rfl (h.move hx npx) hne hweak
      (fun i j hi hj => hab i j hi.1 hj) (hp.add npx py ay)

/-- Each side of a single-vertex cut has at most one vertex deficient by one. -/
theorem side_weak {s a : Zone m n} {v : Pt m n} (hs : Good s) (sub : Sub a s)
    (boundary : ∀ p u, a p → s u → near p u → ¬a u → u=v)
    (only : ∀ x y, a x → a y → near x v → near y v → x=y) : Almost a := by
  have bad (x : Pt m n) (hx : a x) (no : ¬Two a x) : near x v := by
    apply Classical.byContradiction; intro ne
    apply no
    apply (hs _ (sub _ hx)).restrict
    intro u hu hxu
    apply Classical.byContradiction; intro hn
    exact ne ((boundary x u hx hu hxu hn) ▸ hxu)
  constructor
  · intro x hx
    obtain ⟨p,q,hp,hq,xp,xq,ne⟩ := hs x (sub _ hx)
    by_cases a1 : a p
    · exact ⟨p,a1,xp⟩
    by_cases a2 : a q
    · exact ⟨q,a2,xq⟩
    exact False.elim (ne ((boundary _ _ hx hp xp a1).trans (boundary _ _ hx hq xq a2).symm))
  · exact fun x y hx hy nx ny => only _ _ hx hy (bad x hx nx) (bad y hy ny)

theorem split_lonely {s : Zone m n} (hs : Good s) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hf : ¬Full s) {i : Fin m} (ei : row s i = 1) :
    ∃ a b p, Three s a b p ∧ NonemptyZ a ∧ NonemptyZ b ∧ Good a ∧ Good b ∧ Narrow p := by
  obtain ⟨z,hz⟩ := missed hf
  obtain ⟨v,hv,vi,un,low,high⟩ := lonely hs hz ei hn
  let a : Zone m n := fun p => s p ∧ rank z p.1 < rank z i
  let b : Zone m n := fun p => s p ∧ rank z i < rank z p.1
  have split3 : Three s a b (One v) := by
    intro p
    by_cases e : p=v
    · subst p; simp [a,b,One,hv,vi,bit]
    by_cases f : s p
    · have neq : rank z p.1 ≠ rank z i := fun e' => e (un p f (rank_inj e'))
      by_cases g : rank z p.1 < rank z i
      · have q : ¬rank z i < rank z p.1 := by omega
        simp [bit,a,b,One,e,f,g,q]
      · have q : rank z i < rank z p.1 := by omega
        simp [bit,a,b,One,e,f,g,q]
    · simp [bit,a,b,One,e,f]
  have nz (p : Pt m n) (hp : s p) : p.1 ≠ z := by
    intro eq; exact hz p.2 (eq ▸ (show s (p.1,p.2) from hp))
  have apart : Apart a b := by
    intro x y hx hy nearxy
    have xs := hx.2
    have ys := hy.2
    rcases nearxy with ⟨e,_⟩|⟨_,t⟩
    · rw [e] at xs; omega
    · have := t.rank_adj (nz _ hx.1) (nz _ hy.1); omega
  have bd (x y : Pt m n) (hy : s y) (na : ¬a y) (nb : ¬b y) : y=v := by
    apply un _ hy
    apply rank_inj (z:=z)
    have na' : ¬ rank z y.1 < rank z i := fun g => na ⟨hy,g⟩
    have nb' : ¬ rank z i < rank z y.1 := fun g => nb ⟨hy,g⟩
    omega
  have pos (x : Pt m n) (hx : s x) (ne : rank z x.1 ≠ rank z i) (e : near x v) :
      x.2=v.2 ∧ (rank z x.1 + 1 = rank z i ∨ rank z i + 1 = rank z x.1) := by
    rcases e with ⟨g,_⟩|⟨g,t⟩
    · exact False.elim (ne (congrArg (rank z) (g.trans vi)))
    · have z' := t.rank_adj (nz _ hx) (nz _ hv); rw [vi] at z'; exact ⟨g,z'⟩
  have wa : Almost a := by
    apply side_weak (v:=v) hs (fun _ h => h.1)
    · exact fun x y hx hy e f => bd x y hy f (fun g => apart x y hx g e)
    intro x y hx hy ax ay
    have xp := hx.2
    have yp := hy.2
    obtain ⟨px,rx⟩ := pos x hx.1 (by omega) ax
    obtain ⟨py,ry⟩ := pos y hy.1 (by omega) ay
    exact Prod.ext (rank_inj (z:=z) (by omega)) (px.trans py.symm)
  have wb : Almost b := by
    apply side_weak (v:=v) hs (fun _ h => h.1)
    · exact fun x y hx hy e f => bd x y hy (fun g => apart.rev x y hx g e) f
    intro x y hx hy ax ay
    have xp := hx.2
    have yp := hy.2
    obtain ⟨px,rx⟩ := pos x hx.1 (by omega) ax
    obtain ⟨py,ry⟩ := pos y hy.1 (by omega) ay
    exact Prod.ext (rank_inj (z:=z) (by omega)) (px.trans py.symm)
  obtain ⟨u,r,h1,hu,gu,hb,hr⟩ :=
    peel hm hn hs split3 low wa apart (singleton_narrow v)
  obtain ⟨w,p,h2,hw,gw,_,hp⟩ := peel hm hn hs h1.perm high wb hb.rev hr
  exact ⟨u,w,p,h2.perm,hu,hw,gu,gw,hp⟩

end
end GridMax

/- 04. The parity inequality for parts missing a row and a column. -/

namespace GridMax
noncomputable section
open Classical
variable {m n : Nat}

def Fat (s : Zone m n) := ∀ i, row s i ≠ 1
def Profile (s : Zone m n) :=
  4 + odds s + odds (tr s) ≤ size s ∨
    (size s = 9 ∧ odds s = 3 ∧ odds (tr s) = 3)

theorem Fat.lower {s : Zone m n} (h : Fat s) :
    2*lines s + odds s ≤ size s := by
  unfold odds lines size
  rw [← tot_mul, ← tot_add]
  apply tot_le
  intro i
  by_cases hi : ∃ j,s (i,j)
  · rw [bit_pos hi]
    have a := row_pos hi
    have b := h i
    omega
  · rw [bit_neg hi,row_empty hi]; omega

theorem Fat.two {s : Zone m n} (h : Fat s) (ne : NonemptyZ s) : 2 ≤ lines (tr s) := by
  obtain ⟨⟨i,j⟩,hj⟩ := ne
  have a := row_pos (s:=s) (i:=i) ⟨j,hj⟩
  have b := h i
  have c := row_bound s i
  omega

theorem Fat.thin {s : Zone m n} (h : Fat s) (t : lines (tr s) ≤ 2) :
    odds s = 0 := by
  have e : (fun i => row s i % 2) = (fun _ => 0) := by
    funext i
    have := row_bound s i
    have := h i
    omega
  simp [odds,e]

theorem fat_profile {s : Zone m n} (ne : NonemptyZ s) (ha : Fat s)
    (hb : Fat (tr s)) : Profile s := by
  have na : NonemptyZ (tr s) := by obtain ⟨x,hx⟩ := ne; exact ⟨x.swap,hx⟩
  have s1 := ha.two ne
  have s2 := hb.two na
  have l := ha.lower
  have r := hb.lower
  have tX := odds_lines s
  have tY := odds_lines (tr s)
  rw [tr_tr] at s2
  rw [size_tr] at r
  unfold Profile
  by_cases h : lines s ≤ 2
  · have e := hb.thin h; omega
  by_cases j : lines (tr s) ≤ 2
  · have e := ha.thin j; omega
  omega

theorem Profile.three {s : Zone m n} (h : Profile s) :
    3 + odds s + odds (tr s) ≤ size s := by unfold Profile at h; omega

theorem Profile.weight {s : Zone m n} (h : Profile s) :
    12 + 2 * odds s + 3 * odds (tr s) ≤ 3 * size s := by unfold Profile at h; omega

/-- The parity inequality for every class missing a row and a column.
The proof does not need connectivity of the class. -/
theorem planar (hm : 2≤m) (hn : 2≤n) {s : Zone m n}
    (ne : NonemptyZ s) (hs : Good s) (noR : ¬Full s) (noC : ¬Full (tr s)) :
    Profile s := by
  suffices ∀ d : Nat, ∀ s : Zone m n, size s=d → NonemptyZ s → Good s →
      ¬Full s → ¬Full (tr s) → Profile s from this _ s rfl ne hs noR noC
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s e ne hs noR noC
    by_cases ff : Fat s ∧ Fat (tr s)
    · exact fat_profile ne ff.1 ff.2
    have cut : ∃ a b p, Three s a b p ∧ NonemptyZ a ∧ NonemptyZ b ∧
        Good a ∧ Good b ∧ Narrow p := by
      by_cases h : Fat s
      · have bad : ∃ i, row (tr s) i = 1 := Classical.byContradiction
          (fun no => ff ⟨h,fun i he => no ⟨i,he⟩⟩)
        obtain ⟨i,hi⟩ := bad
        obtain ⟨a,b,p,h,⟨u,hu⟩,⟨v,hv⟩,ha,hb,hp⟩ := split_lonely hs.flip hn hm noC hi
        refine ⟨tr a,tr b,tr p,h.flip,⟨u.swap,hu⟩,⟨v.swap,hv⟩,ha.flip,hb.flip,?_⟩
        simpa only [Narrow,tr_tr,size_tr,Nat.add_comm] using hp
      · have bad : ∃ i, row s i = 1 := Classical.byContradiction
          (fun no => h fun i he => no ⟨i,he⟩)
        obtain ⟨i,hi⟩ := bad
        exact split_lonely hs hm hn noR hi
    obtain ⟨a,b,p,z,na,nb,ga,gb,hp⟩ := cut
    have sa := size_pos na
    have sb := size_pos nb
    have vol := z.vol
    have ta := (ih _ (show size a < d by omega) a rfl na ga
      (fun f => noR (full_mono z.sub f))
      (fun f => noC (full_mono z.flip.sub f))).three
    have tb := (ih _ (show size b < d by omega) b rfl nb gb
      (fun f => noR (full_mono z.perm.sub f))
      (fun f => noC (full_mono z.perm.flip.sub f))).three
    have rowOdd := z.odd
    have colOdd := z.flip.odd
    have ar := odds_lines p
    have ac := odds_lines (tr p)
    unfold Narrow at hp
    left; omega

end
end GridMax

/- 05. Reducing arbitrary colour classes to the connected case. -/

namespace GridMax
noncomputable section
open Classical
variable {m n : Nat}

/-- Either the class obeys the local inequality or one projection is full
    and the opposite odd-line count admits a stronger bound. -/
def Heavy (s : Zone m n) := Full s ∧ m + odds (tr s) ≤ size s + 1

def Cases (s : Zone m n) :=
  12 + 2 * odds s + 3 * odds (tr s) ≤ 3 * size s ∨ Heavy s ∨ Heavy (tr s)

theorem Heavy.extend {s a b : Zone m n} (e : Parts s a b) (sub : Sub a s)
    (h : Heavy a) : Heavy s := by
  refine ⟨full_mono sub h.1,?_⟩
  have one := h.2
  have two := e.flip.odd
  have three := odds_size (tr b)
  rw [size_tr] at three
  rw [e.vol]; omega

theorem narrow_cases (hm : 2≤m) (hn : 2≤n) {s : Zone m n}
    (ne : NonemptyZ s) (hs : Good s) (h : Narrow s) : Cases s := by
  unfold Narrow at h
  by_cases f : Full s
  · right; left; refine ⟨f,?_⟩
    have l := full_lines f
    have t := odds_lines (tr s)
    omega
  by_cases g : Full (tr s)
  · right; right; refine ⟨g,?_⟩
    rw [tr_tr,size_tr]
    have l := full_lines g
    have t := odds_lines s
    omega
  exact Or.inl (planar hm hn ne hs f g).weight

def ClosedIn (s a : Zone m n) :=
  ∀ p q, a p → s q → near p q → a q

/-- Grow a connected component, recording only the two projection sizes. -/
theorem component {s : Zone m n} (ne : NonemptyZ s) :
    ∃ a, Sub a s ∧ NonemptyZ a ∧ Narrow a ∧ ClosedIn s a := by
  suffices ∀ d : Nat, ∀ u : Zone m n, size s - size u=d → Sub u s →
      NonemptyZ u → Narrow u →
      ∃ a, Sub a s ∧ NonemptyZ a ∧ Narrow a ∧ ClosedIn s a by
    obtain ⟨p,hp⟩ := ne
    exact this _ (One p) rfl (fun q eq => (show q=p from eq).symm ▸ hp)
      ⟨p,rfl⟩ (singleton_narrow p)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u e h hu w
    by_cases closed : ClosedIn s u
    · exact ⟨u,h,hu,w,closed⟩
    have step : ∃ p q, u p ∧ s q ∧ near p q ∧ ¬u q := by
      apply Classical.byContradiction; intro no
      exact closed (fun p q hp hq hne => Classical.byContradiction
        (fun bad => no ⟨p,q,hp,hq,hne,bad⟩))
    obtain ⟨p,q,hp,hq,edge,nq⟩ := step
    have sub : Sub (Insert u q) s := by
      intro x hx
      rcases hx with hx|hx
      · exact h x hx
      · subst x; exact hq
    have le := size_mono sub
    have plus := insert_size nq
    have lt : size s - size (Insert u q) < d := by omega
    exact ih _ lt (Insert u q) rfl sub ⟨q,Or.inr rfl⟩ (w.add nq hp edge.rev)

theorem Parts.perm {s a b : Zone m n} (e : Parts s a b) :
    Parts s b a := by intro p; rw [e p,Nat.add_comm]

theorem cases_all (hm : 2≤m) (hn : 2≤n) {s : Zone m n} (ne : NonemptyZ s)
    (hs : Good s) : Cases s := by
  suffices ∀ d : Nat, ∀ s : Zone m n, size s = d → NonemptyZ s → Good s → Cases s from
    this _ s rfl ne hs
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s ed ne hs
    obtain ⟨a,sub,na,nr,closed⟩ := component ne
    have ga : Good a := fun p hp =>
      (hs p (sub p hp)).restrict (fun q hq e => closed p q hp hq e)
    by_cases all : Sub s a
    · have eq : s=a := funext fun p => propext ⟨all p,sub p⟩
      rw [eq]; exact narrow_cases hm hn na ga nr
    let b : Zone m n := fun p => s p ∧ ¬a p
    have nb : NonemptyZ b := by
      apply Classical.byContradiction; intro no
      exact all (fun p hp => Classical.byContradiction (fun ap => no ⟨p,hp,ap⟩))
    have sb : Sub b s := fun _ h => h.1
    have gb : Good b := by
      intro p hp
      exact (hs p hp.1).restrict (fun q hq e =>
        ⟨hq, fun aq => hp.2 (closed q p aq hp.1 e.rev)⟩)
    have e : Parts s a b := by
      intro p
      by_cases h : a p
      · simp [b,bit,h,sub p h]
      · simp [b,bit,h]
    have vol := e.vol
    have va := size_pos na
    have cb := ih _ (show size b < d by omega) b rfl nb gb
    rcases narrow_cases hm hn na ga nr with pa|pa|pa
    · rcases cb with pb|pb|pb
      · left
        have r := e.odd
        have c := e.flip.odd
        omega
      · exact Or.inr (Or.inl (Heavy.extend e.perm sb pb))
      · exact Or.inr (Or.inr (Heavy.extend e.perm.flip (fun p => sb p.swap) pb))
    · exact Or.inr (Or.inl (Heavy.extend e sub pa))
    · exact Or.inr (Or.inr (Heavy.extend e.flip (fun p => sub p.swap) pa))

end
end GridMax

/- 06. The column cost of a part with no full row. -/

namespace GridMax
noncomputable section
open Classical
variable {m n : Nat}

theorem min_exists {α : Type} (P : α → Prop) (f : α → Nat) {i : α} (hi : P i) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  suffices ∀ d : Nat, ∀ i : α, f i = d → P i → ∃ x, P x ∧ ∀ y, P y → f x ≤ f y from
    this _ i rfl hi
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i ei hi
    by_cases h : ∃ y, P y ∧ f y < f i
    · obtain ⟨y,hy,lt⟩ := h
      exact ih (f y) (by omega) y rfl hy
    · exact ⟨i,hi,fun y hy => Nat.le_of_not_gt (fun lt => h ⟨y,hy,lt⟩)⟩

theorem rank_le (z j : Fin n) : rank z j ≤ n := by unfold rank; split <;> omega

theorem endpoints {s : Zone m n} {i : Fin m} {p : Fin n} (hp : s (i,p)) (z : Fin n) :
    ∃ a b, s (i,a) ∧ s (i,b) ∧
      (∀ j, s (i,j) → rank z a ≤ rank z j) ∧ (∀ j, s (i,j) → rank z j ≤ rank z b) := by
  obtain ⟨a,ha,lo⟩ := min_exists (fun j => s (i,j)) (rank z) hp
  obtain ⟨b,hb,hi⟩ := min_exists (fun j => s (i,j)) (fun j => n - rank z j) hp
  refine ⟨a,b,ha,hb,lo,?_⟩
  intro j hj
  have := hi j hj
  have := rank_le z j
  have := rank_le z b
  omega

theorem endpoint_vertical {s : Zone m n} (hm : 2≤m) (hs : Good s)
    {i : Fin m} {z p : Fin n} (hz : ¬s (i,z)) (hp : s (i,p))
    (h : (∀ j, s (i,j) → rank z p ≤ rank z j) ∨
         (∀ j, s (i,j) → rank z j ≤ rank z p)) :
    ∃ l, s (l,p) ∧ i≠l := by
  apply Classical.byContradiction; intro no
  have horiz (u : Pt m n) (hu : s u) (e : near (i,p) u) :
      u.1=i ∧ s (i,u.2) ∧
       (rank z p + 1 = rank z u.2 ∨ rank z u.2 + 1 = rank z p) := by
    rcases u with ⟨a,b⟩
    rcases e with ⟨g,t⟩|⟨g,t⟩
    · change i=a at g; subst a
      have pz : p≠z := fun eq => hz (eq ▸ hp)
      have bz : b≠z := fun eq => hz (eq ▸ hu)
      exact ⟨rfl,hu,t.rank_adj pz bz⟩
    · change p=b at g; subst b
      exact False.elim (no ⟨a,hu,t.ne hm⟩)
  obtain ⟨x,y,hx,hy,ax,ay,ne⟩ := hs (i,p) hp
  obtain ⟨xi,xs,xr⟩ := horiz x hx ax
  obtain ⟨yi,ys,yr⟩ := horiz y hy ay
  apply ne
  apply Prod.ext (xi.trans yi.symm)
  apply rank_inj (z:=z)
  rcases h with h|h
  · have := h x.2 xs; have := h y.2 ys; omega
  · have := h x.2 xs; have := h y.2 ys; omega

theorem column_cost {s : Zone m n} (hm : 5≤m) (hn : 5≤n) (ne : NonemptyZ s)
    (hs : Good s) (gap : ∀ i, ∃ j, ¬s (i,j)) : 4+odds (tr s) ≤ size s := by
  let f (j : Fin n) := row (tr s) j / 2
  have bill : size s = 2 * tot f + odds (tr s) :=
    (size_tr s).symm.trans (parity_tot (row (tr s)))
  by_cases two : ∃ i p q, s (i,p) ∧ s (i,q) ∧ p ≠ q
  · obtain ⟨i,p,q,hp,hq,nepq⟩ := two
    obtain ⟨z,hz⟩ := gap i
    obtain ⟨a,b,ha,hb,lo,hi⟩ := endpoints hp z
    have hne : a≠b := by
      intro e; subst b
      apply nepq
      apply rank_inj (z:=z)
      have := lo p hp; have := lo q hq
      have := hi p hp; have := hi q hq
      omega
    have cost (j : Fin n) (hj : s (i,j)) (ep : (∀ t, s (i,t) → rank z j ≤ rank z t) ∨
        (∀ t, s (i,t) → rank z t ≤ rank z j)) : 1 ≤ f j := by
      obtain ⟨l,hl,nel⟩ := endpoint_vertical (by omega) hs hz hj ep
      have v : 1+1 ≤ row (tr s) j := pair_sum_le (fun t => bit (s (t,j))) i l nel 1
        (by simp [bit,hj]) (by simp [bit,hl])
      unfold f; omega
    have w := pair_sum_le f a b hne 1 (cost a ha (.inl lo)) (cost b hb (.inr hi))
    omega
  · obtain ⟨⟨i,j⟩,hp⟩ := ne
    have all : ∀ l, s (l,j) := by
      intro l
      apply Classical.byContradiction; intro hz
      obtain ⟨a,_,ha,_,low,_⟩ := endpoints (s:=tr s) (i:=j) (p:=i) hp l
      obtain ⟨b,hb,diff⟩ := endpoint_vertical (s:=tr s) (i:=j) (z:=l)
        (by omega) hs.flip hz ha (.inl low)
      exact two ⟨a,j,b,ha,hb,diff⟩
    have total : row (tr s) j=m := by
      have e : (fun l => bit (tr s (j,l))) = fun _ => 1 :=
        funext fun l => bit_pos (all l)
      simp [row,e]
    have g := tot_at f j
    have w : f j = m/2 := by unfold f; rw [total]
    omega

end
end GridMax

/- 07. Summing the bounds over the colours. -/

namespace GridMax
noncomputable section
open Classical

variable {m n k : Nat}
abbrev Family (m n k : Nat) := Fin k → Zone m n
structure Partition (s : Family m n k) : Prop where
  cover : ∀ p, tot (fun i => bit (s i p)) = 1
  used : ∀ i, NonemptyZ (s i)
  good : ∀ i, Good (s i)

def rev (s : Family m n k) : Family n m k := fun i => tr (s i)

theorem Partition.flip {s : Family m n k} (h : Partition s) : Partition (rev s) where
  cover := fun p => h.cover p.swap
  used := fun i => by obtain ⟨p,hp⟩ := h.used i; exact ⟨p.swap,hp⟩
  good := fun i => (h.good i).flip

theorem Partition.rows {s : Family m n k} (h : Partition s) (x : Fin m) :
    tot (fun i => row (s i) x) = n := by
  rw [show (fun i => row (s i) x) =
         (fun i => tot (fun j => bit (s i (x,j)))) from rfl,
      swap_tot (fun i j => bit (s i (x,j)))]
  have g : (fun j => tot (fun i => bit (s i (x,j)))) = fun _ => 1 :=
    funext fun j => h.cover (x,j)
  simp [g]

theorem Partition.area {s : Family m n k} (h : Partition s) :
    tot (fun i => size (s i)) = m*n := by
  unfold size
  rw [swap_tot (fun i => row (s i))]
  rw [total_congr h.rows,tot_const]

theorem Partition.odd {s : Family m n k} (h : Partition s) (on' : n%2 = 1) :
    m ≤ tot (fun i => odds (s i)) := by
  unfold odds
  rw [swap_tot (fun i x => row (s i) x % 2)]
  have L : tot (fun _ : Fin m => 1) = m := by simp
  refine Nat.le_trans (Nat.le_of_eq L.symm) (tot_le ?_)
  intro x
  have h1 := h.rows x
  have h2 := parity_tot (fun i => row (s i) x)
  omega

theorem Partition.gaps {s : Family m n k} (h : Partition s)
    {i j : Fin k} (ne : i≠j) (hi : Full (s i)) : ∀ a, ∃ b, ¬s j (a,b) := by
  intro a
  obtain ⟨b,hb⟩ := hi a
  refine ⟨b,?_⟩
  intro jb
  have g := pair_sum_le (fun t => bit (s t (a,b))) i j ne 1
    (by simp [bit,hb]) (by simp [bit,jb])
  rw [h.cover] at g; omega

theorem heavy_bound {s : Family m n k} (h : Partition s) (hm : 5≤m) (hn : 5≤n)
    (om : m%2=1) {i : Fin k} (hi : Heavy (s i)) :
    4*k + m + n ≤ m*n + 5 := by
  have b : tot (fun j => 4 + (m-5)*bit (j=i) + odds (tr (s j))) ≤
      tot (fun j => size (s j)) := by
    apply tot_le
    intro j
    by_cases ji : j=i
    · subst j
      rw [bit_pos rfl,Nat.mul_one]
      have := hi.2; omega
    · rw [bit_neg ji,Nat.mul_zero,Nat.add_zero]
      exact column_cost hm hn (h.used j) (h.good j) (h.gaps (Ne.symm ji) hi.1)
  rw [tot_add,tot_add,tot_const,tot_mul,tot_one,h.area] at b
  have o : n ≤ tot (fun i => odds (tr (s i))) := h.flip.odd om
  omega

theorem local_bound {s : Family m n k} (h : Partition s) (om : m%2=1)
    (on' : n%2=1) (each : ∀ i, 12+2*odds (s i)+3*odds (tr (s i)) ≤ 3*size (s i)) :
    12*k + 2*m + 3*n ≤ 3*(m*n) := by
  have b : tot (fun j => 12+2*odds (s j)+3*odds (tr (s j))) ≤
      tot (fun j => 3*size (s j)) := tot_le each
  rw [tot_add,tot_add,tot_const,tot_mul,tot_mul,tot_mul,h.area] at b
  have o : n ≤ tot (fun i => odds (tr (s i))) := h.flip.odd om
  have t := h.odd on'
  omega

theorem area_identity (om : m%2=1) (on' : n%2=1) :
    m*n + 1 = 4*((m/2)*(n/2)) + m + n := by
  have alg (a b : Nat) : (2*a+1)*(2*b+1)+1 = 4*(a*b)+(2*a+1)+(2*b+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    rw [show 2*a*(2*b)=4*(a*b) by
      rw [Nat.mul_assoc,Nat.mul_left_comm a 2,← Nat.mul_assoc 2 2]]
    omega
  have z (a b : Nat) (ex : m=2*a+1) (ey : n=2*b+1) :
      m*n + 1 = 4*(a*b) + m + n := by rw [ex,ey]; exact alg a b
  exact z (m/2) (n/2) (by omega) (by omega)

theorem bounds {s : Family m n k} (h : Partition s)
    (hm : 5≤m) (hn : 5≤n) (om : m%2=1) (on' : n%2=1) :
    (12*k + 2*m + 3*n ≤ 3*(m*n)) ∨ (4*k+m+n ≤ m*n+5) := by
  by_cases a : ∃ i, Heavy (s i)
  · obtain ⟨i,hi⟩ := a; exact .inr (heavy_bound h hm hn om hi)
  by_cases b : ∃ i, Heavy (tr (s i))
  · obtain ⟨i,hi⟩ := b
    have bd := heavy_bound h.flip hn hm on' (i:=i) hi
    rw [Nat.mul_comm n m] at bd
    right; omega
  left
  apply local_bound h om on'
  intro i
  rcases cases_all (by omega) (by omega) (h.used i) (h.good i) with w|w|w
  · exact w
  · exact False.elim (a ⟨i,w⟩)
  · exact False.elim (b ⟨i,w⟩)

/-- Global upper bound, with m representing the shorter coordinate. -/
theorem upper_partition {s : Family m n k} (h : Partition s)
    (hm : 5≤m) (horder : m≤n) (om : m%2=1) (on' : n%2=1) :
    k ≤ (m/2)*(n/2) + max 1 ((m-3)/12) := by
  have a := area_identity om on'
  have b := bounds h hm (by omega) om on'
  omega

def classes (f : Pt m n → Fin k) : Family m n k := fun i p => f p = i
def AllUsed (f : Pt m n → Fin k) := ∀ i, ∃ p, f p = i
def Majority (f : Pt m n → Fin k) :=
  ∀ p, ∃ x y, f x = f p ∧ f y = f p ∧ near p x ∧ near p y ∧ x ≠ y

theorem class_partition {f : Pt m n → Fin k} (used : AllUsed f) (h : Majority f) :
    Partition (classes f) where
  cover := by
    intro p
    unfold classes
    have e : (fun i => bit (f p = i)) = (fun i => bit (i = f p)) :=
      funext fun i => congrArg bit (propext eq_comm)
    rw [e,tot_one]
  used := used
  good := by
    intro i p hp
    change f p = i at hp
    subst i
    exact h p

theorem upper {f : Pt m n → Fin k} (hm : 5≤m) (horder : m≤n)
    (om : m%2=1) (on' : n%2=1) (used : AllUsed f) (h : Majority f) :
    k ≤ (m/2)*(n/2) + max 1 ((m-3)/12) :=
  upper_partition (class_partition used h) hm horder om on'

theorem upper_local {f : Pt m n → Fin k} (hm : 5≤m) (horder : m≤n)
    (om : m%2=1) (on' : n%2=1) (used : AllUsed f) (h : Majority f)
    (miss : ∀ i, ¬ Full (classes f i) ∧ ¬ Full (tr (classes f i))) :
    k ≤ (m/2)*(n/2) + (m-3)/12 := by
  have part := class_partition used h
  have w := local_bound part om on' (fun i =>
    (planar (by omega) (by omega) (part.used i) (part.good i)
      (miss i).1 (miss i).2).weight)
  have a := area_identity om on'
  omega

end
end GridMax

/- 08. An additive calculus for finite families of pieces. -/

/-!
Exact tiling calculus. A "load" counts how many pieces cover each point.
Bills add even before disjointness is checked, so we only need to check
that the final total load is one. The bill is area minus four per part.
-/
namespace GridMax
noncomputable section
open Classical
variable {m n k : Nat}

abbrev Surface (m n : Nat) := Pt m n → Nat
def mask (s : Zone m n) : Surface m n := fun p => bit (s p)
def area (u : Surface m n) := tot (fun i => tot (fun j => u (i,j)))
def Ready (b : Bool) (s : Zone m n) :=
  NonemptyZ s ∧ Good s ∧ (b=true → ¬Full s ∧ ¬Full (tr s))
def Built (b : Bool) (u : Surface m n) (d : Nat) :=
  ∃ l : List (Zone m n), (∀ z ∈ l, Ready b z) ∧
    (∀ p, (l.map (fun z => bit (z p))).sum = u p) ∧
    4*l.length + d = area u

theorem area_add (u v : Surface m n) :
    area (fun p => u p + v p) = area u + area v := by
  unfold area; rw [← tot_add]; apply total_congr
  intro i; exact tot_add _ _

theorem area_unit (m n : Nat) : area (fun _ : Pt m n => 1) = m*n := by
  simp [area]

variable {b : Bool} {u v : Surface m n} {d e : Nat}

theorem Built.empty (b : Bool) (m n : Nat) : Built b (fun _ : Pt m n => 0) 0 := by
  refine ⟨[],?_,?_,?_⟩ <;> simp [area]

theorem Built.one (s : Zone m n) (ok : Ready b s) (bill : 4+d = size s) :
    Built b (mask s) d := by
  refine ⟨[s],?_,?_,?_⟩
  · simpa using ok
  · simp [mask]
  · exact bill

theorem Built.add (hu : Built b u d) (hv : Built b v e) :
    Built b (fun p => u p + v p) (d+e) := by
  obtain ⟨l,hl,pl,el⟩ := hu
  obtain ⟨r,hr,pr,er⟩ := hv
  refine ⟨l++r,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hl z h
    · exact hr z h
  · intro p; rw [List.map_append,List.sum_append,pl,pr]
  · rw [List.length_append,area_add]; omega

theorem Built.change_load (hu : Built b u d) (eq : ∀ p, u p=v p) : Built b v d :=
  (funext eq : u=v) ▸ hu

theorem Built.join {s x y : Zone m n} (h : Parts s x y) (hx : Built b (mask x) d)
    (hy : Built b (mask y) e) : Built b (mask s) (d+e) :=
  (hx.add hy).change_load (fun p => (h p).symm)

theorem Built.sum {f : Fin k → Surface m n} {g : Fin k → Nat}
    (h : ∀ i, Built b (f i) (g i)) :
    Built b (fun p => tot (fun i => f i p)) (tot g) := by
  unfold tot
  induction List.finRange k with
  | nil => exact Built.empty _ _ _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a).add ih

theorem tot_get {α : Type} (l : List α) (f : α → Nat) :
    tot (fun i => f (l.get i)) = (l.map f).sum := by
  have e : (List.finRange l.length).map l.get = l := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  unfold tot
  have h : (List.finRange l.length).map (fun i => f (l.get i)) = l.map f := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map f) e
  rw [h]

theorem realize (h : Built b (fun _ : Pt m n => 1) d)
    (eq : 4*k+d=m*n) :
    ∃ f : Pt m n → Fin k, AllUsed f ∧ Majority f ∧
        (b=true → ∀ i, ¬Full (classes f i) ∧ ¬Full (tr (classes f i))) := by
  obtain ⟨l,hl,load,bill⟩ := h
  rw [area_unit] at bill
  have ke : k=l.length := by omega
  subst k
  let s : Family m n l.length := l.get
  have hs (i : Fin l.length) : Ready b (s i) := hl _ (l.get_mem i)
  have unit (p : Pt m n) : tot (fun i => bit (s i p))=1 :=
    (tot_get l (fun z => bit (z p))).trans (load p)
  have covers (p : Pt m n) : ∃ i,s i p := by
    apply Classical.byContradiction; intro no
    have z : (fun i => bit (s i p)) = fun _ => 0 :=
      funext fun i => bit_neg (fun he => no ⟨i,he⟩)
    have u := unit p
    simp [z] at u
  let f : Pt m n → Fin l.length := fun p => choose (covers p)
  have own (p : Pt m n) : s (f p) p := choose_spec (covers p)
  have un (p : Pt m n) (i : Fin l.length) (hp : s i p) : f p=i := by
    apply Classical.byContradiction; intro ne
    have v := pair_sum_le (fun j => bit (s j p)) (f p) i ne 1
      (by simp [bit,own p]) (by simp [bit,hp])
    rw [unit] at v; omega
  refine ⟨f,?_,?_,?_⟩
  · intro i; obtain ⟨p,hp⟩ := (hs i).1; exact ⟨p,un p i hp⟩
  · intro p
    obtain ⟨x,y,hx,hy,ax,ay,e⟩ := (hs (f p)).2.1 p (own p)
    exact ⟨x,y,un x _ hx,un y _ hy,ax,ay,e⟩
  · intro h i
    have sub : Sub (classes f i) (s i) := by
      intro p hp; change f p=i at hp; exact hp ▸ own p
    obtain ⟨r,c⟩ := (hs i).2.2 h
    exact ⟨fun g => r (full_mono sub g),fun g =>
      c (full_mono (s:=tr (classes f i)) (fun p => sub p.swap) g)⟩

end
end GridMax

/- 09. Tiling rectangles by sides of length two and three. -/

namespace GridMax
noncomputable section
open Classical
variable {m n : Nat}

theorem rank_onto (z : Fin n) (t : Nat) (h : t<n) : ∃ j, rank z j = t := by
  by_cases e : z.val+t<n
  · refine ⟨⟨z.val+t,e⟩,?_⟩
    unfold rank; simp only; split <;> omega
  · refine ⟨⟨z.val+t-n,by omega⟩,?_⟩
    unfold rank; simp only; split <;> omega

theorem rank_step {z i j : Fin n} (h : rank z i + 1 = rank z j) : Step i j := by
  unfold Step
  unfold rank at h
  split at h <;> split at h <;> omega

def strip (z : Fin n) (a l : Nat) (i : Fin n) :=
  a ≤ rank z i ∧ rank z i < a+l

theorem strip_count (z : Fin n) (a l : Nat) (h : a+l ≤ n) :
    tot (fun i => bit (strip z a l i)) = l := by
  induction l with
  | zero =>
    have e : (fun i => bit (strip z a 0 i)) = fun _ => 0 := by
      funext i; apply bit_neg; unfold strip; omega
    simp [e]
  | succ l ih =>
    obtain ⟨j,hj⟩ := rank_onto z (a+l) (by omega)
    have e : (fun i => bit (strip z a (l+1) i)) =
        fun i => bit (strip z a l i) + bit (i=j) := by
      funext i
      by_cases eq : i=j
      · subst i
        rw [bit_pos (show strip z a (l+1) j by unfold strip;omega),
          bit_neg (show ¬strip z a l j by unfold strip;omega), bit_pos rfl]
      · have ne : rank z i ≠ rank z j := fun h => eq (rank_inj h)
        have same : strip z a (l+1) i = strip z a l i := by
          apply propext; unfold strip; omega
        rw [same,bit_neg eq,Nat.add_zero]
    rw [e,tot_add,tot_one,ih (by omega)]

theorem strip_adj {z i : Fin n} {a l : Nat} (h : a+l ≤ n) (lo : 2≤l)
    (hi : strip z a l i) : ∃ j, strip z a l j ∧ Step i j := by
  unfold strip at hi
  by_cases e : rank z i+1 < a+l
  · obtain ⟨j,hj⟩ := rank_onto z (rank z i + 1) (by omega)
    exact ⟨j,by unfold strip; omega,rank_step hj.symm⟩
  · obtain ⟨j,hj⟩ := rank_onto z (rank z i - 1) (by omega)
    have r : rank z j + 1=rank z i := by omega
    exact ⟨j,by unfold strip;omega,(rank_step r).rev⟩

def rect (x : Fin m) (a h : Nat) (y : Fin n) (c w : Nat) : Zone m n :=
  fun p => strip x a h p.1 ∧ strip y c w p.2

theorem rect_size (x : Fin m) (a h : Nat) (y : Fin n) (c w : Nat)
    (hx : a+h≤m) (hy : c+w≤n) : size (rect x a h y c w) = h*w := by
  have e : row (rect x a h y c w) = fun i => w * bit (strip x a h i) := by
    funext i
    by_cases s : strip x a h i
    · simp only [row,rect,s,true_and]
      simpa [bit] using strip_count y c w hy
    · simp [row,rect,bit,s]
  unfold size
  rw [e,tot_mul,strip_count x a h hx,Nat.mul_comm]

theorem strip_miss {z : Fin n} {a l : Nat} (_h : a+l≤n) (hl : l<n) :
    ∃ i, ¬strip z a l i := by
  by_cases e : a=0
  · obtain ⟨i,hi⟩ := rank_onto z l hl
    exact ⟨i,by unfold strip;omega⟩
  · obtain ⟨i,hi⟩ := rank_onto z 0 (by omega)
    exact ⟨i,by unfold strip;omega⟩

theorem rect_ready (b : Bool) (x : Fin m) (a h : Nat) (y : Fin n) (c w : Nat)
    (hx : a+h≤m) (hy : c+w≤n) (h1 : 2≤h) (w1 : 2≤w) (h2 : h<m) (w2 : w<n) :
    Ready b (rect x a h y c w) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := rank_onto x a (by omega)
    obtain ⟨j,hj⟩ := rank_onto y c (by omega)
    exact ⟨(i,j),by change strip x a h i ∧ strip y c w j; unfold strip; omega⟩
  · rintro ⟨i,j⟩ ⟨hi,hj⟩
    obtain ⟨u,hu,eu⟩ := strip_adj hx h1 hi
    obtain ⟨v,hv,ev⟩ := strip_adj hy w1 hj
    exact ⟨(u,j),(i,v),⟨hu,hj⟩,⟨hi,hv⟩,.inr ⟨rfl,eu⟩,.inl ⟨rfl,ev⟩,
      fun e => eu.ne (by omega) (congrArg Prod.fst e).symm⟩
  · intro _
    obtain ⟨i,hi⟩ := strip_miss (z:=x) hx h2
    obtain ⟨j,hj⟩ := strip_miss (z:=y) hy w2
    constructor
    · intro all; obtain ⟨t,ht⟩ := all i; exact hi ht.1
    · intro all; obtain ⟨t,ht⟩ := all j; exact hj ht.2

def debt (h w : Nat) : Nat :=
  if h%2=0 then (if w%2=0 then 0 else h)
  else (if w%2=0 then w else h+w-1)

theorem debt_split_h {h w : Nat} (hh : 4≤h) (hw : 2≤w) :
    debt h w = debt 2 w + debt (h-2) w := by
  have e : (h-2)%2=h%2 := by omega
  by_cases p : h%2=0 <;> by_cases r : w%2=0 <;> simp [debt,e,p,r] <;> omega

theorem debt_split_w {h w : Nat} (hh : 2≤h) (hw : 4≤w) :
    debt h w = debt h 2 + debt h (w-2) := by
  have e : (w-2)%2=w%2 := by omega
  by_cases p : h%2=0 <;> by_cases r : w%2=0 <;> simp [debt,e,p,r] <;> omega

theorem parts_h (x : Fin m) (a h : Nat) (y : Fin n) (c w : Nat) (hl : 4≤h) :
    Parts (rect x a h y c w) (rect x a 2 y c w) (rect x (a+2) (h-2) y c w) := by
  intro p
  unfold rect strip bit
  split <;> split <;> split <;> omega

theorem parts_w (x : Fin m) (a h : Nat) (y : Fin n) (c w : Nat) (wl : 4≤w) :
    Parts (rect x a h y c w) (rect x a h y c 2) (rect x a h y (c+2) (w-2)) := by
  intro p
  unfold rect strip bit
  split <;> split <;> split <;> omega

/-- Split both cyclic intervals into pairs and, when odd, one triple. -/
theorem pave (b : Bool) (hm : 5≤m) (hn : 5≤n) (x : Fin m) (a h : Nat)
    (y : Fin n) (c w : Nat) (hx : a+h≤m) (hy : c+w≤n) (h1 : 2≤h) (w1 : 2≤w) :
    Built b (mask (rect x a h y c w)) (debt h w) := by
  suffices ∀ d : Nat, ∀ a h c w, h+w=d → a+h≤m → c+w≤n → 2≤h → 2≤w →
      Built b (mask (rect x a h y c w)) (debt h w) from
    this _ a h c w rfl hx hy h1 w1
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a h c w hd hx hy lh lw
    by_cases e : 4≤h
    · rw [debt_split_h e lw]
      exact Built.join (parts_h x a h y c w e)
        (ih (2+w) (by omega) a 2 c w rfl (by omega) hy (by omega) lw)
        (ih (h-2+w) (by omega) (a+2) (h-2) c w rfl (by omega) hy (by omega) lw)
    by_cases g : 4≤w
    · rw [debt_split_w lh g]
      exact Built.join (parts_w x a h y c w g)
        (ih (h+2) (by omega) a h c 2 rfl hx (by omega) lh (by omega))
        (ih (h+(w-2)) (by omega) a h (c+2) (w-2) rfl hx (by omega) lh (by omega))
    apply Built.one _ (rect_ready b x a h y c w hx hy lh lw (by omega) (by omega))
    rw [rect_size x a h y c w hx hy]
    rcases (show h=2 ∨ h=3 by omega) with hh|hh <;>
      rcases (show w=2 ∨ w=3 by omega) with ww|ww <;> subst h <;> subst w <;> decide

end
end GridMax

/- 10. A coarse square packing with one marked cell per row. -/

namespace GridMax
noncomputable section
open Classical
variable {k q : Nat}

/-- Operations on the coarse k-cycle. All index arithmetic is written
    without division by a variable, to keep the proofs elementary. -/
def nxt (i : Fin k) : Fin k :=
  ⟨if i.val+1<k then i.val+1 else 0, by split <;> omega⟩
def prv (i : Fin k) : Fin k :=
  ⟨if i.val=0 then k-1 else i.val-1, by split <;> omega⟩
def dbl (i : Fin k) : Fin k :=
  ⟨if 2*i.val<k then 2*i.val else 2*i.val-k, by split <;> omega⟩
def turn (i : Fin k) (t : Nat) (h : t<k) : Fin k :=
  ⟨if i.val+t<k then i.val+t else i.val+t-k, by split <;> omega⟩

theorem forward (x i : Fin k) : x = nxt i ↔ i = prv x := by
  rw [Fin.ext_iff, Fin.ext_iff]
  unfold nxt prv; simp only
  split <;> split <;> omega

theorem rank_turn (z : Fin k) (t : Nat) (h : t<k) : rank z (turn z t h)=t := by
  unfold rank turn; simp only
  split <;> split <;> omega

theorem turn_nxt (z : Fin k) (t : Nat) (h : t+1<k) :
    nxt (turn z t (by omega)) = turn z (t+1) h := by
  apply Fin.ext
  simp only [nxt,turn]
  split <;> split <;> split <;> omega

theorem dbl_nxt (h : 3≤k) (z : Fin k) :
    dbl (nxt z) = turn (dbl z) 2 (by omega) := by
  apply Fin.ext
  simp only [dbl,nxt,turn]
  repeat (any_goals split)
  all_goals omega

theorem rank_shift (h : 3≤k) (z j : Fin k) (t : Nat) (ht : t+2<k) :
    rank (turn z 2 (by omega)) j = t ↔ rank z j=t+2 := by
  unfold rank turn; simp only
  split <;> split <;> split <;> omega

def startCol (e : k=4*q+1) (i : Fin k) (t : Fin q) : Fin k :=
  turn (dbl i) (4*t.val+3) (by omega)
def squareOn (e : k=4*q+1) (t : Fin q) (i x y : Fin k) :=
  (x=i ∨ x=nxt i) ∧ (y=startCol e i t ∨ y=nxt (startCol e i t))

theorem square_col (e : k=4*q+1) (t : Fin q) (i y : Fin k) :
    (y=startCol e i t ∨ y=nxt (startCol e i t)) ↔
      (rank (dbl i) y = 4*t.val+3 ∨ rank (dbl i) y = 4*t.val+4) := by
  have a : rank (dbl i) (startCol e i t)=4*t.val+3 := rank_turn _ _ _
  have b : rank (dbl i) (nxt (startCol e i t))=4*t.val+4 := by
    unfold startCol
    rw [turn_nxt _ _ (by omega),rank_turn]
  constructor
  · rintro (rfl|rfl)
    · exact .inl a
    · exact .inr b
  · rintro (h|h)
    · exact .inl (rank_inj (h.trans a.symm))
    · exact .inr (rank_inj (h.trans b.symm))

theorem square_formula (e : k=4*q+1) (t : Fin q) (i x y : Fin k) :
    squareOn e t i x y ↔
    ((i=x ∧ (rank (dbl x) y = 4*t.val+3 ∨ rank (dbl x) y = 4*t.val+4)) ∨
     (i=prv x ∧ (rank (dbl x) y = 4*t.val+1 ∨ rank (dbl x) y = 4*t.val+2))) := by
  have ht := t.isLt
  have lo : 3≤k := by omega
  have one : rank (dbl (nxt i)) y = 4*t.val+1 ↔ rank (dbl i) y = 4*t.val+3 := by
    rw [dbl_nxt lo]; exact rank_shift lo _ _ _ (by omega)
  have two : rank (dbl (nxt i)) y = 4*t.val+2 ↔ rank (dbl i) y = 4*t.val+4 := by
    rw [dbl_nxt lo]; exact rank_shift lo _ _ _ (by omega)
  unfold squareOn
  rw [square_col]
  constructor
  · rintro ⟨a|b,u⟩
    · subst x; exact Or.inl ⟨rfl,u⟩
    · subst x; exact Or.inr ⟨(forward _ i).mp rfl, u.imp one.mpr two.mpr⟩
  · rintro (⟨a,h⟩|⟨a,h⟩)
    · subst x; exact ⟨Or.inl rfl,h⟩
    · have hx := (forward x i).mpr a
      subst x; exact ⟨Or.inr rfl,h.imp one.mp two.mp⟩

theorem square_value (e : k=4*q+1) (t : Fin q) (x y : Fin k) :
    tot (fun i => bit (squareOn e t i x y)) =
    bit (4*t.val < rank (dbl x) y ∧ rank (dbl x) y ≤ 4*t.val+4) := by
  by_cases p : rank (dbl x) y = 4*t.val+3 ∨ rank (dbl x) y = 4*t.val+4
  · rw [bit_pos (show 4*t.val < rank (dbl x) y ∧ rank (dbl x) y ≤ 4*t.val+4 by omega)]
    apply Eq.trans _ (tot_one x)
    apply total_congr; intro i
    apply congrArg bit; apply propext
    rw [square_formula e]
    have r : ¬(rank (dbl x) y=4*t.val+1 ∨ rank (dbl x) y=4*t.val+2) := by omega
    simp [p,r]
  by_cases r : rank (dbl x) y = 4*t.val+1 ∨ rank (dbl x) y = 4*t.val+2
  · rw [bit_pos (show 4*t.val < rank (dbl x) y ∧ rank (dbl x) y ≤ 4*t.val+4 by omega)]
    apply Eq.trans _ (tot_one (prv x))
    apply total_congr; intro i
    apply congrArg bit; apply propext
    rw [square_formula e]; simp [p,r]
  · rw [bit_neg (show ¬(4*t.val < rank (dbl x) y ∧ rank (dbl x) y ≤ 4*t.val+4) by omega)]
    have v : (fun i => bit (squareOn e t i x y)) = fun _ => 0 := by
      funext i; apply bit_neg; rw [square_formula e]; simp [p,r]
    rw [v]; simp

theorem rank_lt (x y : Fin k) : rank x y < k := by
  unfold rank; split <;> omega

theorem rank_self (x : Fin k) : rank x x=0 := by simp [rank]

theorem exact_coarse (e : k=4*q+1) (x y : Fin k) :
    tot (fun i => bit (x=i ∧ y=dbl i)) +
    tot (fun t : Fin q => tot (fun i => bit (squareOn e t i x y))) = 1 := by
  have tval := fun (t : Fin q) => square_value e t x y
  rw [total_congr tval]
  by_cases z : y=dbl x
  · subst y
    have h : (fun i => bit (x=i ∧ dbl x=dbl i)) = fun i => bit (i=x) := by
      funext i
      by_cases e : x=i
      · subst i; simp
      · simp [bit,e,Ne.symm e]
    rw [h,tot_one]
    simp [rank_self,bit]
  have h : (fun i => bit (x=i ∧ y=dbl i)) = fun _ => 0 := by
    funext i; apply bit_neg; exact fun g => z (g.1.symm ▸ g.2)
  rw [h,tot_const,Nat.mul_zero,Nat.zero_add]
  have rp : 0 < rank (dbl x) y := by
    have n : rank (dbl x) y ≠ 0 := fun u => z (rank_inj (u.trans (rank_self (dbl x)).symm))
    omega
  have rlt := rank_lt (dbl x) y
  let t0 : Fin q := ⟨(rank (dbl x) y - 1)/4,by omega⟩
  apply Eq.trans _ (tot_one t0)
  apply total_congr; intro t
  apply congrArg bit; apply propext
  rw [Fin.ext_iff]
  dsimp [t0]; omega

end
end GridMax

/- 11. Expanding coarse cells into odd intervals. -/

namespace GridMax
noncomputable section
open Classical
variable {m n k q : Nat}

def band (hk : 1≤k) (x : Fin m) : Fin k :=
  ⟨min (x.val/3) (k-1),by omega⟩

def base (hm : 3*k ≤ m) (i : Fin k) : Fin m := ⟨3*i.val,by omega⟩
def span1 (m : Nat) (i : Fin k) := if i.val+1=k then m-3*i.val else 3
def span2 (m : Nat) (i : Fin k) := span1 m i + span1 m (nxt i)

theorem single_specs (hm : 3*k ≤ m) (om : m%2=1) (ok : k%2=1) (i : Fin k) :
    3≤span1 m i ∧ span1 m i ≤ m ∧ span1 m i % 2=1 := by
  unfold span1; split <;> omega

theorem pair_specs (hk : 3≤k) (hm : 3*k ≤ m) (om : m%2=1) (ok : k%2=1) (i : Fin k) :
    2≤span2 m i ∧ span2 m i ≤ m ∧ span2 m i % 2=0 := by
  have a := single_specs hm om ok i
  have b := single_specs hm om ok (nxt i)
  have v : span2 m i ≤ m := by
    simp only [span2,span1,nxt]
    repeat (any_goals split)
    all_goals omega
  unfold span2 at *
  omega

theorem band_one (hk : 1≤k) (hm : 3*k≤m) (i : Fin k) (x : Fin m) :
    strip (base hm i) 0 (span1 m i) x ↔ band hk x=i := by
  rw [Fin.ext_iff]
  have := i.isLt
  by_cases low : 3*i.val ≤ x.val <;> by_cases last : i.val+1=k <;>
    simp [strip,base,rank,span1,band,low,last] <;> omega

theorem band_two (hk : 3≤k) (hm : 3*k≤m) (i : Fin k) (x : Fin m) :
    strip (base hm i) 0 (span2 m i) x ↔
      (band (show 1≤k by omega) x=i ∨ band (show 1≤k by omega) x=nxt i) := by
  rw [Fin.ext_iff, Fin.ext_iff]
  have iz := i.isLt
  have hk1 : ¬1=k := by omega
  by_cases low : 3*i.val ≤ x.val <;> by_cases last : i.val+1=k <;>
    by_cases mid : i.val+1<k <;> by_cases pen : i.val+1+1=k <;>
      simp [strip,base,rank,span2,span1,band,nxt,low,last,mid,pen,hk1] <;> omega

theorem sum_span1 (hk : 1≤k) (hm : 3*k≤m) :
    tot (span1 (k:=k) m) = m := by
  let last : Fin k := ⟨k-1,by omega⟩
  have e : span1 (k:=k) m = fun i => 3+(m-3*k)*bit (i=last) := by
    funext i
    unfold span1
    by_cases h : i=last
    · rw [bit_pos h,Nat.mul_one]; subst i; dsimp [last]; split <;> omega
    · rw [bit_neg h,Nat.mul_zero]; have : i.val ≠ k-1 := fun e => h (Fin.ext e)
      split <;> omega
  rw [e,tot_add,tot_const,tot_mul,tot_one]
  omega

theorem sum_dbl (ok : k%2=1) (hn : 3*k≤n) :
    tot (fun i : Fin k => span1 n (dbl i)) = n := by
  let last : Fin k := ⟨k/2,by omega⟩
  have e : (fun i : Fin k => span1 n (dbl i)) = fun i => 3+(n-3*k)*bit (i=last) := by
    funext i
    have special : (dbl i).val + 1=k ↔ i=last := by
      rw [Fin.ext_iff]
      simp only [last,dbl]; split <;> omega
    unfold span1
    by_cases h : i=last
    · have r := special.mpr h
      rw [bit_pos h,Nat.mul_one]; split <;> omega
    · have r : ¬(dbl i).val+1=k := fun a => h (special.mp a)
      simp [h,bit,r]
  rw [e,tot_add,tot_const,tot_mul,tot_one]; omega

def markBill (m n : Nat) (i : Fin k) := span1 m i + span1 n (dbl i) - 1

theorem marked_cost (hm : 3*k≤m) (hn : 3*k≤n) (ok : k%2=1) (om : m%2=1) :
    tot (markBill (k:=k) m n) = m+n-k := by
  have eq : (fun i : Fin k => markBill m n i + 1) =
      (fun i => span1 m i + span1 n (dbl i)) := by
    funext i; have := single_specs hm om ok i; unfold markBill; omega
  have v := congrArg tot eq
  rw [tot_add,tot_const,tot_add,sum_span1 (by omega) hm,sum_dbl ok hn] at v
  omega

end
end GridMax

/- 12. Nonspanning lower bound for all odd lengths. -/

namespace GridMax
noncomputable section
open Classical
variable {m n q k : Nat}
def Marked (m n : Nat) (hk : 1≤k) (i : Fin k) : Surface m n := fun p =>
  bit (band hk p.1=i ∧ band hk p.2=dbl i)
def Chunk (m n : Nat) (e : k=4*q+1) (t : Fin q) (i : Fin k) : Surface m n := fun p =>
  bit (squareOn e t i (band (show 1≤k by omega) p.1) (band (show 1≤k by omega) p.2))

theorem lift_mark (hm : 5≤m) (hn : 5≤n) (xm : 3*k≤m) (yn : 3*k≤n)
    (om : m%2=1) (on' : n%2=1) (ok : k%2=1) (i : Fin k) :
    Built true (Marked m n (show 1≤k by omega) i) (markBill m n i) := by
  obtain ⟨a,b,c⟩ := single_specs xm om ok i
  obtain ⟨u,v,w⟩ := single_specs yn on' ok (dbl i)
  have z := pave true hm hn (base xm i) 0 (span1 m i) (base yn (dbl i)) 0 (span1 n (dbl i))
    (by omega) (by omega) (by omega) (by omega)
  have de : debt (span1 m i) (span1 n (dbl i))=markBill m n i := by simp [debt,c,w,markBill]
  rw [de] at z
  apply z.change_load
  intro p
  unfold Marked mask rect
  rw [band_one (by omega), band_one (by omega)]

theorem lift_square (hm : 5≤m) (hn : 5≤n) (xm : 3*k≤m) (yn : 3*k≤n)
    (om : m%2=1) (on' : n%2=1) (e : k=4*q+1) (t : Fin q) (i : Fin k) :
    Built true (Chunk m n e t i) 0 := by
  have ht := t.isLt
  have hk : 3≤k := by omega
  have ok : k%2=1 := by omega
  let j := startCol e i t
  obtain ⟨a,b,c⟩ := pair_specs hk xm om ok i
  obtain ⟨u,v,w⟩ := pair_specs hk yn on' ok j
  have z := pave true hm hn (base xm i) 0 (span2 m i) (base yn j) 0 (span2 n j)
    (by omega) (by omega) a u
  have de : debt (span2 m i) (span2 n j)=0 := by simp [debt,c,w]
  rw [de] at z
  apply z.change_load
  intro p
  unfold mask rect Chunk squareOn
  rw [band_two hk,band_two hk]

theorem lifted (hm : 5≤m) (hn : 5≤n) (xm : 3*k≤m) (yn : 3*k≤n)
    (om : m%2=1) (on' : n%2=1) (e : k=4*q+1) :
    Built true (fun _ : Pt m n => 1) (m+n-k) := by
  have hk : 1≤k := by omega
  have ok : k%2=1 := by omega
  have marks := Built.sum (f:=Marked m n hk) (g:=markBill m n)
    (lift_mark hm hn xm yn om on' ok)
  rw [marked_cost xm yn ok om] at marks
  have chunks := Built.sum (f:=fun t => fun p => tot (fun i => Chunk m n e t i p))
    (g:=fun _ : Fin q => 0) (fun t =>
      (show Built true (fun p => tot (fun i => Chunk m n e t i p)) 0 from by
        have z := Built.sum (f:=Chunk m n e t) (g:=fun _ => 0)
          (lift_square hm hn xm yn om on' e t)
        rw [tot_const,Nat.mul_zero] at z; exact z))
  rw [tot_const,Nat.mul_zero] at chunks
  apply (marks.add chunks).change_load
  intro p
  exact exact_coarse e (band hk p.1) (band hk p.2)

theorem lower_local (hm : 5≤m) (le : m≤n) (om : m%2=1) (on' : n%2=1) :
    ∃ f : Pt m n → Fin ((m/2)*(n/2) + (m-3)/12),
      AllUsed f ∧ Majority f ∧ ∀ i, ¬Full (classes f i) ∧ ¬Full (tr (classes f i)) := by
  let q := (m-3)/12
  have cert := lifted (q:=q) (k:=4*q+1) hm (show 5≤n by omega)
    (by unfold q; omega) (by unfold q; omega) om on' rfl
  have a := area_identity om on'
  have eq : 4*((m/2)*(n/2)+(m-3)/12)+(m+n-(4*q+1))=m*n := by unfold q; omega
  obtain ⟨f,hf,hg,h⟩ := realize cert eq
  exact ⟨f,hf,hg,h rfl⟩

end
end GridMax

/- 13. The cross construction and sharp results for all odd lengths. -/

namespace GridMax
noncomputable section
open Classical
variable {m n k : Nat}

theorem both_steps (h : 5≤k) (i : Fin k) :
    Step i (nxt i) ∧ Step i (prv i) ∧ nxt i ≠ prv i := by
  simp only [Step,nxt,prv,ne_eq,Fin.ext_iff]
  repeat (any_goals split)
  all_goals omega

def Cross (x : Fin m) (y : Fin n) : Zone m n := fun p => p.1=x ∨ p.2=y

theorem cross_ready (hm : 5≤m) (hn : 5≤n) (x : Fin m) (y : Fin n) :
    Ready false (Cross x y) := by
  refine ⟨⟨(x,y),Or.inl rfl⟩,?_,by simp⟩
  rintro ⟨i,j⟩ (ex|ey)
  · obtain ⟨f,b,ne⟩ := both_steps hn j
    exact ⟨(i,nxt j),(i,prv j),Or.inl ex,Or.inl ex,
      .inl ⟨rfl,f⟩,.inl ⟨rfl,b⟩,fun e => ne (congrArg Prod.snd e)⟩
  · obtain ⟨f,b,ne⟩ := both_steps hm i
    exact ⟨(nxt i,j),(prv i,j),Or.inr ey,Or.inr ey,
      .inr ⟨rfl,f⟩,.inr ⟨rfl,b⟩,fun e => ne (congrArg Prod.fst e)⟩

theorem cut_cross (x : Fin m) (y : Fin n) :
    Parts (fun _ => True) (Cross x y) (rect x 1 (m-1) y 1 (n-1)) := by
  have strip_eq {k : Nat} (p z : Fin k) : strip z 1 (k-1) p ↔ p≠z := by
    have nz : rank z p=0 ↔ p=z := by
      constructor
      · intro h; exact rank_inj (h.trans (rank_self z).symm)
      · intro h; subst p; exact rank_self z
    have b := rank_lt z p
    unfold strip
    omega
  intro p
  unfold Cross rect
  rw [strip_eq,strip_eq]
  by_cases r : p.1=x <;> by_cases c : p.2=y <;> simp [bit,r,c]

theorem minus_one_product (hm : 5≤m) (hn : 5≤n) :
    (m-1)*(n-1)+m+n=m*n+1 := by
  have aux (a b : Nat) : a*b+(a+1)+(b+1)=(a+1)*(b+1)+1 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
  have g := aux (m-1) (n-1)
  rw [show m-1+1=m by omega,show n-1+1=n by omega] at g
  exact g

theorem cross_build (hm : 5≤m) (hn : 5≤n) (om : m%2=1) (on' : n%2=1) :
    Built false (fun _ : Pt m n => 1) (m+n-5) := by
  let x : Fin m := ⟨0,by omega⟩
  let y : Fin n := ⟨0,by omega⟩
  have e := cut_cross x y
  have vol := e.vol
  rw [rect_size _ _ _ _ _ _ (by omega) (by omega)] at vol
  have all : size (fun _ : Pt m n => True) = m*n := by
    have eq : row (fun _ : Pt m n => True) = fun _ => n := by
      funext i
      simp [row,bit]
    rw [size,eq,tot_const]
  rw [all] at vol
  have aux := minus_one_product hm hn
  have first := Built.one (Cross x y) (cross_ready hm hn x y)
    (d:=m+n-5) (by omega)
  have second := pave false hm hn x 1 (m-1) y 1 (n-1)
    (by omega) (by omega) (by omega) (by omega)
  have zero : debt (m-1) (n-1)=0 := by
    have a : (m-1)%2=0 := by omega
    have b : (n-1)%2=0 := by omega
    simp [debt,a,b]
  rw [zero] at second
  exact (Built.join e first second).change_load (fun _ => bit_pos True.intro)

theorem lower_cross (hm : 5≤m) (hn : 5≤n) (om : m%2=1) (on' : n%2=1) :
    ∃ f : Pt m n → Fin ((m/2)*(n/2)+1), AllUsed f ∧ Majority f := by
  have id := area_identity om on'
  have eq : 4*((m/2)*(n/2)+1)+(m+n-5)=m*n := by omega
  obtain ⟨f,u,g,_⟩ := realize (cross_build hm hn om on') eq
  exact ⟨f,u,g⟩

/-- The extremal number, in the convention m ≤ n, both odd and at least 5. -/
def value (m n : Nat) := (m/2)*(n/2) + max 1 ((m-3)/12)

theorem exact_odd_tori (hm : 5≤m) (le : m≤n) (om : m%2=1) (on' : n%2=1) :
    (∃ f : Pt m n → Fin (value m n), AllUsed f ∧ Majority f) ∧
    (∀ k : Nat, ∀ f : Pt m n → Fin k, AllUsed f → Majority f → k ≤ value m n) := by
  refine ⟨?_,fun _ _ u g => upper hm le om on' u g⟩
  unfold value
  by_cases eq : (m-3)/12 ≤ 1
  · rw [Nat.max_eq_left eq]
    exact lower_cross hm (by omega) om on'
  · rw [Nat.max_eq_right (show 1 ≤ (m-3)/12 by omega)]
    obtain ⟨f,u,g,_⟩ := lower_local hm le om on'
    exact ⟨f,u,g⟩

def Local (f : Pt m n → Fin k) :=
  ∀ i, ¬Full (classes f i) ∧ ¬Full (tr (classes f i))

theorem exact_local (hm : 5≤m) (le : m≤n) (om : m%2=1) (on' : n%2=1) :
    (∃ f : Pt m n → Fin ((m/2)*(n/2)+(m-3)/12), AllUsed f ∧ Majority f ∧ Local f) ∧
    (∀ k : Nat, ∀ f : Pt m n → Fin k,
      AllUsed f → Majority f → Local f → k ≤ (m/2)*(n/2)+(m-3)/12) :=
  ⟨lower_local hm le om on', fun _ _ u g l => upper_local hm le om on' u g l⟩

end
end GridMax

/- 14. Stability of repeated bits. -/

namespace GridMax
variable {m n k : Nat}

/-- A bit repeated within each group stays fixed, for all assignments of
    bits to the groups. At a vertex of degree four the tie-preserving
    majority update is fixed precisely if two neighbours agree with it. -/
def EveryAssignment (f : Pt m n → Fin k) :=
  ∀ a : Fin k → Fin 2, Majority (fun p => a (f p))

theorem stable_iff (f : Pt m n → Fin k) :
    EveryAssignment f ↔ Majority f := by
  constructor
  · intro stable p
    let a : Fin k → Fin 2 := fun i => if i=f p then 1 else 0
    have recover (i : Fin k) (hi : a i = a (f p)) : i=f p := by
      by_cases h : i=f p
      · exact h
      · simp [a,h] at hi
    obtain ⟨x,y,hx,hy,ax,ay,ne⟩ := stable a p
    exact ⟨x,y,recover _ hx,recover _ hy,ax,ay,ne⟩
  · intro valid a p
    obtain ⟨x,y,hx,hy,ax,ay,ne⟩ := valid p
    exact ⟨x,y,congrArg a hx,congrArg a hy,ax,ay,ne⟩

/-- The binary update rule: keep the current bit if at least two distinct
    neighbours agree with it, and toggle otherwise. On the degree-four
    tori of this paper this is majority with ties preserving the old bit. -/
noncomputable def update (b : Pt m n → Fin 2) (p : Pt m n) : Fin 2 := by
  classical
  exact if Two (fun q => b q = b p) p then b p else if b p = 0 then 1 else 0

theorem update_fixed (b : Pt m n → Fin 2) : update b = b ↔ Majority b := by
  constructor
  · intro eq p
    have same := congrFun eq p
    change Two (fun q => b q = b p) p
    apply Classical.byContradiction
    intro h
    by_cases e : b p = 0
    · unfold update at same
      rw [ite_eq_right h,ite_eq_left e,e] at same
      exact (by decide : (1 : Fin 2) ≠ 0) same
    · unfold update at same
      rw [ite_eq_right h,ite_eq_right e] at same
      exact e same.symm
  · intro good
    funext p
    unfold update
    exact ite_eq_left (good p)

def encode (f : Pt m n → Fin k) (a : Fin k → Fin 2) (p : Pt m n) := a (f p)

/-- Distinct messages give distinct grids, and every such grid is fixed. -/
def StableCode (f : Pt m n → Fin k) :=
  (∀ a b, encode f a = encode f b → a=b) ∧
  (∀ a, update (encode f a) = encode f a)

theorem code_iff (f : Pt m n → Fin k) : StableCode f ↔ AllUsed f ∧ Majority f := by
  constructor
  · rintro ⟨inj,fixed⟩
    refine ⟨?_,(stable_iff f).mp (fun a => (update_fixed _).mp (fixed a))⟩
    intro i
    apply Classical.byContradiction
    intro miss
    let a : Fin k → Fin 2 := fun j => if j=i then 1 else 0
    let b : Fin k → Fin 2 := fun _ => 0
    have eq : encode f a = encode f b := by
      funext p
      have ne : f p ≠ i := fun e => miss ⟨p,e⟩
      simp [encode,a,b,ne]
    have bad := congrFun (inj a b eq) i
    simp [a,b] at bad
  · rintro ⟨used,valid⟩
    refine ⟨?_,fun a => (update_fixed _).mpr ((stable_iff f).mpr valid a)⟩
    intro a b eq
    funext i
    obtain ⟨p,rfl⟩ := used i
    exact congrFun eq p

theorem exact_bit_capacity (hm : 5≤m) (le : m≤n) (om : m%2=1) (on' : n%2=1) :
    (∃ f : Pt m n → Fin (value m n), StableCode f) ∧
    (∀ k : Nat, ∀ f : Pt m n → Fin k, StableCode f → k ≤ value m n) := by
  obtain ⟨⟨f,u,g⟩,up⟩ := exact_odd_tori hm le om on'
  refine ⟨⟨f,(code_iff f).mpr ⟨u,g⟩⟩,?_⟩
  intro k z h
  obtain ⟨a,b⟩ := (code_iff z).mp h
  exact up k z a b

/-- Algebraic breakpoint for the formula; interpreted under the same length
    hypotheses as exact_odd_tori, this identifies the first counterexample. -/
theorem improvement (m n : Nat) :
    1 + (m/2)*(n/2) < value m n ↔ 27 ≤ m := by
  unfold value
  omega

end GridMax

/- 15. Direct finite certificate, independent of the general argument. -/

/-!
A kernel-checked, explicit counterexample to the torus clause of Conjecture 4
in arXiv:2608.27669v1. No library beyond Lean 4 Std is needed.

The graph has exactly the four neighbours (i ± 1, j), (i, j ± 1) modulo 27.
The closed computation is only for the lower bound 171, not for optimality.
-/
namespace Torus27

abbrev Coord := Fin 27
abbrev Label := Fin 171

def wrap (i : Nat) : Coord := ⟨i % 27, Nat.mod_lt _ (by decide)⟩

def same (c d : Label) : Nat := if c.val = d.val then 1 else 0

def score (f : Coord → Coord → Label) (i j : Coord) : Nat :=
  let a := f i j
  same a (f (wrap (i.val + 1)) j) + same a (f (wrap (i.val + 26)) j) +
  same a (f i (wrap (j.val + 1))) + same a (f i (wrap (j.val + 26)))

def Majority (f : Coord → Coord → Label) : Prop :=
  ∀ i j : Coord, 2 ≤ score f i j

def UsesAll (f : Coord → Coord → Label) : Prop :=
  ∀ k : Label, ∃ i j : Coord, f i j = k

/-- The macro cell has local offset d = column - 2 row (mod 9).
    At d=0 take one 3 by 3. Otherwise locate the 6 by 6 parent block
    and divide it into nine 2 by 2 squares. -/
def colour (x y : Coord) : Label :=
  let i := x.val / 3
  let d := (y.val / 3 + 18 - 2 * i) % 9
  let b := if d % 4 = 1 ∨ d % 4 = 2 then 1 else 0
  let r := (i + 9 - b) % 9
  let a := (d + 2 * b) / 5
  let u := (x.val % 3 + 3 * b) / 2
  let v := (y.val % 3 + 3 * ((d + 1) % 2)) / 2
  let z := if d = 0 then 19 * i else 19 * r + 1 + 9 * a + 3 * u + v
  ⟨z % 171, Nat.mod_lt _ (by decide)⟩

/-- A representative vertex for each of the 171 labels. -/
def rep (k : Label) : Coord × Coord :=
  let i := k.val / 19
  let h := k.val % 19
  let t := h - 1
  if h = 0 then (wrap (3 * i), wrap (6 * i))
  else (wrap (3 * i + 2 * (t % 9 / 3)),
        wrap (6 * i + 9 + 12 * (t / 9) + 2 * (t % 3)))

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem check_reps : ∀ k : Label, colour (rep k).1 (rep k).2 = k := by
  decide +kernel

theorem check_neighbours : ∀ i j : Coord, 2 ≤ score colour i j := by
  decide +kernel

theorem counterexample :
    1 + (27 / 2) * (27 / 2) < 171 ∧
    ∃ f : Coord → Coord → Label, UsesAll f ∧ Majority f := by
  refine ⟨by decide, colour, ?_, check_neighbours⟩
  intro k
  exact ⟨(rep k).1, (rep k).2, check_reps k⟩

end Torus27

/- 16. Connecting the concrete labelling to the general upper bound. -/

namespace Torus27

def next (a : Coord) := wrap (a.val+1)
def prev (a : Coord) := wrap (a.val+26)

theorem dirs : ∀ a : Coord,
    GridMax.Step a (next a) ∧ GridMax.Step a (prev a) ∧
    next a ≠ prev a ∧ next a ≠ a ∧ prev a ≠ a := by
  unfold GridMax.Step
  decide +kernel

def gridColour (p : GridMax.Pt 27 27) := colour p.1 p.2

theorem used : GridMax.AllUsed gridColour := by
  intro k; exact ⟨rep k, check_reps k⟩

theorem to_two {p : GridMax.Pt 27 27} {a b c d : GridMax.Pt 27 27}
    (ha : GridMax.near p a) (hb : GridMax.near p b)
    (hc : GridMax.near p c) (hd : GridMax.near p d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (sum : 2 ≤ same (gridColour p) (gridColour a) + same (gridColour p) (gridColour b) +
      same (gridColour p) (gridColour c) + same (gridColour p) (gridColour d)) :
    ∃ x y, gridColour x=gridColour p ∧ gridColour y=gridColour p ∧
      GridMax.near p x ∧ GridMax.near p y ∧ x≠y := by
  have e (z : GridMax.Pt 27 27) :
      same (gridColour p) (gridColour z) = if gridColour z = gridColour p then 1 else 0 := by
    simp [same, Fin.ext_iff,eq_comm]
  rw [e a,e b,e c,e d] at sum
  by_cases ua : gridColour a=gridColour p
  · by_cases ub : gridColour b=gridColour p
    · exact ⟨a,b,ua,ub,ha,hb,ab⟩
    by_cases uc : gridColour c=gridColour p
    · exact ⟨a,c,ua,uc,ha,hc,ac⟩
    by_cases ud : gridColour d=gridColour p
    · exact ⟨a,d,ua,ud,ha,hd,ad⟩
    simp [ua,ub,uc,ud] at sum
  by_cases ub : gridColour b=gridColour p
  · by_cases uc : gridColour c=gridColour p
    · exact ⟨b,c,ub,uc,hb,hc,bc⟩
    by_cases ud : gridColour d=gridColour p
    · exact ⟨b,d,ub,ud,hb,hd,bd⟩
    simp [ua,ub,uc,ud] at sum
  by_cases uc : gridColour c=gridColour p
  · by_cases ud : gridColour d=gridColour p
    · exact ⟨c,d,uc,ud,hc,hd,cd⟩
    simp [ua,ub,uc,ud] at sum
  by_cases ud : gridColour d=gridColour p <;> simp [ua,ub,uc,ud] at sum

theorem majority_grid : GridMax.Majority gridColour := by
  rintro ⟨i,j⟩
  obtain ⟨ip,im,di,pi,mi⟩ := dirs i
  obtain ⟨jp,jm,dj,_,_⟩ := dirs j
  apply to_two (p:=(i,j)) (a:=(next i,j)) (b:=(prev i,j)) (c:=(i,next j)) (d:=(i,prev j))
    (.inr ⟨rfl,ip⟩) (.inr ⟨rfl,im⟩) (.inl ⟨rfl,jp⟩) (.inl ⟨rfl,jm⟩)
  · exact fun h => di (congrArg Prod.fst h)
  · exact fun h => pi (congrArg Prod.fst h)
  · exact fun h => pi (congrArg Prod.fst h)
  · exact fun h => mi (congrArg Prod.fst h)
  · exact fun h => mi (congrArg Prod.fst h)
  · exact fun h => dj (congrArg Prod.snd h)
  · exact check_neighbours i j

/-- Both directions of the exact extremal result on the 27 by 27 torus. -/
theorem exact_171 :
    (∃ f : GridMax.Pt 27 27 → Fin 171, GridMax.AllUsed f ∧ GridMax.Majority f) ∧
    ∀ k : Nat, ∀ f : GridMax.Pt 27 27 → Fin k,
      GridMax.AllUsed f → GridMax.Majority f → k ≤ 171 := by
  refine ⟨⟨gridColour,used,majority_grid⟩,?_⟩
  intro k f u h
  exact GridMax.upper (by decide) (by decide) (by decide) (by decide) u h
end Torus27

set_option pp.funBinderTypes true
#print GridMax.Step
#print GridMax.near
#print GridMax.AllUsed
#print GridMax.Majority
#print GridMax.value
#print GridMax.StableCode
#check GridMax.exact_odd_tori
#check GridMax.exact_local
#check GridMax.stable_iff
#check GridMax.code_iff
#check GridMax.exact_bit_capacity
#check GridMax.improvement
#check Torus27.exact_171
#print axioms GridMax.exact_odd_tori
#print axioms GridMax.exact_local
#print axioms GridMax.stable_iff
#print axioms GridMax.exact_bit_capacity
#print axioms GridMax.improvement
#print axioms Torus27.counterexample
#print axioms Torus27.exact_171
