import OddTori

/-!
# Statement audit: modular arrays and the formula printed in the paper

This file specifies the problem without using the predicates of OddTori.lean:
a two-index array, four explicit modular offsets, four 0/1 indicators, and
an explicit requirement that every label occurs. The last theorem translates
both directions of the main result to this formulation. This is a check on
the statement, not a second proof of the extremal inequalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace TorusSpec
variable {m n k : Nat}

def forward (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def backward (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def hit (a b : Fin k) : Nat := if a = b then 1 else 0

def Admissible (f : Fin m → Fin n → Fin k) : Prop :=
  (∀ t : Fin k, ∃ i j, f i j = t) ∧
  (∀ i j, 2 ≤ hit (f (forward i) j) (f i j) +
               hit (f (backward i) j) (f i j) +
               hit (f i (forward j)) (f i j) +
               hit (f i (backward j)) (f i j))

def Feasible (m n k : Nat) : Prop := ∃ f : Fin m → Fin n → Fin k, Admissible f

private theorem forward_val (i : Fin n) :
    (forward i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  change (i.val + 1) % n = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

private theorem backward_val (i : Fin n) :
    (backward i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  change (i.val + n - 1) % n = _
  split
  · rw [show i.val + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + n - 1 = n + (i.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]

private theorem differ (h : 3 ≤ n) (i : Fin n) :
    forward i ≠ backward i ∧ forward i ≠ i ∧ backward i ≠ i := by
  simp only [ne_eq, Fin.ext_iff, forward_val, backward_val]
  split <;> split <;> omega

private theorem step_iff (i j : Fin n) :
    GridMax.Step i j ↔ j = forward i ∨ j = backward i := by
  simp only [GridMax.Step, Fin.ext_iff, forward_val, backward_val]
  split <;> split <;> omega

private theorem near_iff (i : Fin m) (j : Fin n) (x : Fin m × Fin n) :
    GridMax.near (i,j) x ↔
      x = (forward i,j) ∨ x = (backward i,j) ∨
      x = (i,forward j) ∨ x = (i,backward j) := by
  simp only [GridMax.near, step_iff, Prod.ext_iff]
  grind

private theorem count_iff (a b c d t : Fin k) :
    2 ≤ hit a t + hit b t + hit c t + hit d t ↔
       (a=t ∧ b=t) ∨ (a=t ∧ c=t) ∨ (a=t ∧ d=t) ∨
       (b=t ∧ c=t) ∨ (b=t ∧ d=t) ∨ (c=t ∧ d=t) := by
  by_cases ha : a=t <;> by_cases hb : b=t <;> by_cases hc : c=t <;>
    by_cases hd : d=t <;> simp [hit, ha, hb, hc, hd]

private theorem select_two {α : Type} (f : α → Fin k) (t : Fin k)
    (N : α → Prop) (a b c d : α)
    (nb : ∀ x, N x ↔ x=a ∨ x=b ∨ x=c ∨ x=d)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    2 ≤ hit (f a) t + hit (f b) t + hit (f c) t + hit (f d) t ↔
      ∃ x y, f x = t ∧ f y = t ∧ N x ∧ N y ∧ x ≠ y := by
  rw [count_iff]
  have na : N a := (nb a).mpr (.inl rfl)
  have nbb : N b := (nb b).mpr (.inr (.inl rfl))
  have nc : N c := (nb c).mpr (.inr (.inr (.inl rfl)))
  have nd : N d := (nb d).mpr (.inr (.inr (.inr rfl)))
  constructor
  · rintro (⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩)
    · exact ⟨a,b,u,v,na,nbb,ab⟩
    · exact ⟨a,c,u,v,na,nc,ac⟩
    · exact ⟨a,d,u,v,na,nd,ad⟩
    · exact ⟨b,c,u,v,nbb,nc,bc⟩
    · exact ⟨b,d,u,v,nbb,nd,bd⟩
    · exact ⟨c,d,u,v,nc,nd,cd⟩
  · rintro ⟨x,y,hx,hy,nx,ny,ne⟩
    have sx := (nb x).mp nx
    have sy := (nb y).mp ny
    grind

theorem equivalent (hm : 3 ≤ m) (hn : 3 ≤ n) (f : Fin m → Fin n → Fin k) :
    Admissible f ↔
      GridMax.AllUsed (fun p : GridMax.Pt m n => f p.1 p.2) ∧
      GridMax.Majority (fun p : GridMax.Pt m n => f p.1 p.2) := by
  let g : GridMax.Pt m n → Fin k := fun p => f p.1 p.2
  have test (i : Fin m) (j : Fin n) := select_two g (f i j) (GridMax.near (i,j))
    (forward i,j) (backward i,j) (i,forward j) (i,backward j) (near_iff i j)
    (fun e => (differ hm i).1 (congrArg Prod.fst e))
    (fun e => (differ hm i).2.1 (congrArg Prod.fst e))
    (fun e => (differ hm i).2.1 (congrArg Prod.fst e))
    (fun e => (differ hm i).2.2 (congrArg Prod.fst e))
    (fun e => (differ hm i).2.2 (congrArg Prod.fst e))
    (fun e => (differ hn j).1 (congrArg Prod.snd e))
  constructor
  · rintro ⟨cover,h⟩
    refine ⟨?_,fun p => (test p.1 p.2).mp (h p.1 p.2)⟩
    intro t
    obtain ⟨i,j,e⟩ := cover t
    exact ⟨(i,j),e⟩
  · rintro ⟨cover,h⟩
    refine ⟨?_,fun i j => (test i j).mpr (h (i,j))⟩
    intro t
    obtain ⟨p,e⟩ := cover t
    exact ⟨p.1,p.2,e⟩

private theorem arithmetic (om : m%2=1) (on' : n%2=1) :
    (m-1)*(n-1)/4 = (m/2)*(n/2) := by
  have em : m-1 = 2*(m/2) := by omega
  have en : n-1 = 2*(n/2) := by omega
  rw [em, en, Nat.mul_mul_mul_comm 2 (m/2) 2 (n/2),
      Nat.mul_div_cancel_left _ (by decide)]

/-- Direct statement with the paper's formula and the modular score test. -/
theorem exact (hm : 5 ≤ m) (le : m ≤ n) (om : m%2=1) (on' : n%2=1) :
    Feasible m n ((m-1)*(n-1)/4 + max 1 ((m-3)/12)) ∧
      ∀ k : Nat, Feasible m n k → k ≤ (m-1)*(n-1)/4 + max 1 ((m-3)/12) := by
  rw [arithmetic om on']
  obtain ⟨⟨g,used,ok⟩,upper⟩ := GridMax.exact_odd_tori hm le om on'
  refine ⟨⟨fun i j => g (i,j), (equivalent (by omega) (by omega) _).mpr ⟨used,ok⟩⟩,?_⟩
  rintro k ⟨f,h⟩
  obtain ⟨a,b⟩ := (equivalent (by omega) (by omega) f).mp h
  exact upper k _ a b

end TorusSpec

#check TorusSpec.exact
#print axioms TorusSpec.exact
