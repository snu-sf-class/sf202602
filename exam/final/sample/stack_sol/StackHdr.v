From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Export MemHeader.

Module StackHdr.
  Definition loc := (mblock * ptrofs)%type.
  Definition new := fnsig "Stack.new" (fntyp () loc).
  Definition push := fnsig "Stack.push" (fntyp (loc * Z) ()).
  Definition pop := fnsig "Stack.pop" (fntyp loc (option Z)).
End StackHdr.
